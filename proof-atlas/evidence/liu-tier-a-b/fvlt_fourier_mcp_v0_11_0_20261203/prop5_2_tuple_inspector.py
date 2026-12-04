"""Exact finite-coordinate checks on one ordered Liu Prop. 5.2 tuple over Q(i)."""

from gram_pairing import (MAX_DIM, MAX_OUTPUT_BYTES, _adjoint, _difference, _encode,
                          _kernel_basis, _product, _read, _reduce)
from transfer import gaussian_scalar_reader, invalid
import json


LABELS = {"type": "array", "minItems": 1, "maxItems": MAX_DIM,
          "items": {"type": "string", "minLength": 1, "maxLength": 96}, "uniqueItems": True}
REAL = {"type": ["integer", "string"]}
ENTRY = {"oneOf": [REAL, {"type": "array", "minItems": 2, "maxItems": 2, "items": REAL}]}
VALUES = {"type": "array", "minItems": 1, "maxItems": MAX_DIM, "items": {
    "type": "array", "minItems": 1, "maxItems": MAX_DIM, "items": ENTRY}}


def matrix_schema(description):
    return {"type": "object", "description": description, "required": ["rows", "cols", "values"],
            "properties": {"rows": LABELS, "cols": LABELS, "values": VALUES},
            "additionalProperties": False}


PROPERTIES = {key: matrix_schema(description) for key, description in {
    "marked": "Y: source basis rows and ordered marked-vector columns, both labelled.",
    "completion_candidates": "Extra vectors in source coordinates. Greedily extend Y in input order.",
    "arrow": "A: source to target. Rows name the target basis, columns name the source.",
    "source_form": "H: Hermitian Gram matrix in the source basis.",
    "target_form": "G: Hermitian Gram matrix in the target basis.",
    "comparison": "V: source endomorphism in Liu's weighted first-arrow identity.",
    "return_map": "B: return endomorphism in identified source coordinates.",
    "chain_current": "X: current chain on source coordinates, including the base identification.",
    "chain_next": "X': next chain on returned coordinates, including its base identification.",
}.items()}
PROPERTIES["normalization"] = {
    "type": "object", "required": ["w0", "B_xi", "C"], "additionalProperties": False,
    "properties": {"w0": {"type": "integer", "minimum": 1},
                   "B_xi": {"type": "integer", "minimum": 1}, "C": ENTRY},
    "description": "Positive integer w0 and B_xi; nonzero Gaussian rational C."}


def labels(values, name):
    if (not isinstance(values, list) or not 1 <= len(values) <= MAX_DIM
            or any(not isinstance(v, str) or not v.strip() or len(v) > 96 for v in values)
            or len(set(values)) != len(values)):
        invalid(f"{name} requires 1 to {MAX_DIM} distinct nonblank labels of at most 96 characters")
    return values


def read_matrix(spec, name, scalar, rows=None, cols=None):
    if not isinstance(spec, dict) or set(spec) != {"rows", "cols", "values"}:
        invalid(f"{name} requires rows, cols and values")
    rr = labels(spec["rows"], name + ".rows")
    cc = labels(spec["cols"], name + ".cols")
    if (rows is not None and rr != rows) or (cols is not None and cc != cols):
        invalid(f"{name}: ordered basis labels disagree")
    m = _read(spec["values"], name, scalar)
    if len(m) != len(rr) or len(m[0]) != len(cc):
        invalid(f"{name}: matrix dimensions must match its labels")
    return m


def rank(m):
    return len(_reduce(m, len(m[0]))[1])


def labelled(rows, cols, m):
    return {"rows": rows, "cols": cols, "values": _encode(m)}


def identity_report(lhs, rhs, rows, cols):
    defect = _difference(lhs, rhs)
    first = next(({"row": r, "column": c, "lhs": lhs[i][j].encode(),
                   "rhs": rhs[i][j].encode()} for i, r in enumerate(rows)
                  for j, c in enumerate(cols) if defect[i][j]), None)
    return {"status": "equal" if first is None else "unequal", "first_difference": first,
            "defect": labelled(rows, cols, defect)}


def missing(inputs, *names):
    return {"status": "missing_inputs", "missing": [name for name in names if name not in inputs]}


def scaled(m, factor):
    return [[factor * z for z in row] for row in m]


def prop5_2_tuple_inspector(marked, **inputs):
    unknown = set(inputs) - (set(PROPERTIES) - {"marked"})
    if unknown:
        invalid(f"Unknown inputs: {sorted(unknown)}")
    scalar = gaussian_scalar_reader()
    y = read_matrix(marked, "marked", scalar)
    source, marks = marked["rows"], marked["cols"]
    target = None
    if "arrow" in inputs:
        a = read_matrix(inputs["arrow"], "arrow", scalar, cols=source)
        target = inputs["arrow"]["rows"]
    mats = {}
    for name in ("source_form", "comparison", "return_map", "target_form",
                 "chain_current", "chain_next", "completion_candidates"):
        if name not in inputs:
            continue
        if name == "target_form":
            m = read_matrix(inputs[name], name, scalar, target, target)
            if inputs[name]["rows"] != inputs[name]["cols"]:
                invalid("target_form must use the same ordered basis on both axes")
        elif name.startswith("chain_"):
            m = read_matrix(inputs[name], name, scalar, cols=source)
        elif name == "completion_candidates":
            m = read_matrix(inputs[name], name, scalar, rows=source)
        else:
            m = read_matrix(inputs[name], name, scalar, source, source)
        if name.endswith("_form") and m != _adjoint(m):
            invalid(f"{name} must be Hermitian")
        mats[name] = m
    if "normalization" in inputs:
        norm = inputs["normalization"]
        if not isinstance(norm, dict) or set(norm) != {"w0", "B_xi", "C"}:
            invalid("normalization requires w0, B_xi and C")
        if any(type(norm[k]) is not int or norm[k] <= 0 for k in ("w0", "B_xi")):
            invalid("w0 and B_xi must be positive integers")
        weight = _read([[norm["w0"]]], "w0", scalar)[0][0]
        denom = _read([[norm["B_xi"]]], "B_xi", scalar)[0][0]
        constant = _read([[norm["C"]]], "C", scalar)[0][0]
        if not constant:
            invalid("C must be nonzero")
    width = len(marks)
    yrank = rank(y)
    result = {"standing": "Exact finite coordinates supplied by caller over Q(i)",
              "marked": labelled(source, marks, y), "marked_rank": yrank,
              "marked_independent": yrank == width}
    if "completion_candidates" in mats:
        candidate_names = inputs["completion_candidates"]["cols"]
        if set(candidate_names) & set(marks):
            invalid("Extra vector labels must be distinct from marked vector labels")
        extra = mats["completion_candidates"]
        basis = [row.copy() for row in y]
        names = list(marks)
        size = yrank
        for j, name in enumerate(candidate_names):
            if size == len(source):
                break
            proposal = [row + [extra[i][j]] for i, row in enumerate(basis)]
            if rank(proposal) > size:
                basis = proposal
                names.append(name)
                size += 1
        result["completion"] = {"extends_to_basis": yrank == width and size == len(source),
                                "vectors": labelled(source, names, basis)}
    if "arrow" in inputs:
        ay = _product(a, y)
        result["first_arrow"] = {"image": labelled(target, marks, ay),
                                 "injective_on_marked_span": rank(ay) == yrank}
    if "return_map" in mats:
        by = _product(mats["return_map"], y)
        result["return"] = {"image": labelled(source, marks, by),
                            "injective_on_marked_span": rank(by) == yrank}
    gram_fields = ("arrow", "source_form", "target_form", "comparison", "normalization")
    adj_fields = ("arrow", "source_form", "target_form", "return_map")
    for key, fields in (("weighted_gram", gram_fields), ("adjoint_return", adj_fields)):
        if any(name not in inputs for name in fields):
            result[key] = missing(inputs, *fields)
            continue
        # All source test vectors x, with the second argument restricted to span(Y).
        pullback = _product(_adjoint(a), _product(mats["target_form"], ay))
        if key == "weighted_gram":
            rhs = _product(mats["source_form"], _product(mats["comparison"], y))
            result[key] = identity_report(scaled(pullback, weight), scaled(rhs, constant / denom),
                                          source, marks)
        else:
            result[key] = identity_report(pullback, _product(mats["source_form"], by), source, marks)
    gc_fields = ("chain_current", "chain_next", "return_map")
    if all(name in inputs for name in gc_fields):
        current = _product(mats["chain_current"], y)
        kernel, current_rank = _kernel_basis(current, width)
        returned_chain = _product(mats["chain_next"], by)
        failure = _product(returned_chain, kernel)
        bad = next((j for j in range(width - current_rank) if any(row[j] for row in failure)), None)
        result["gc2_kernel_implication"] = {
            "status": "holds" if bad is None else "fails",
            "first_counterexample_marked_coefficients":
                None if bad is None else [row[bad].encode() for row in kernel]}
    else:
        result["gc2_kernel_implication"] = missing(inputs, *gc_fields)
    if len(json.dumps(result).encode()) > MAX_OUTPUT_BYTES:
        invalid("The encoded output exceeds 256 KiB")
    return result
