"""Exact Hermitian pairing of a transported marked family against independent probes."""

from dataclasses import dataclass
from fractions import Fraction
import json

from transfer import gaussian_scalar_reader, invalid


MAX_DIM = 8
OUTPUT_LIMIT = 10**256
MAX_OUTPUT_BYTES = 262_144


@dataclass(frozen=True)
class Gaussian:
    re: Fraction
    im: Fraction

    def __bool__(self):
        return bool(self.re or self.im)

    def __add__(self, other):
        return Gaussian(self.re + other.re, self.im + other.im)

    def __sub__(self, other):
        return Gaussian(self.re - other.re, self.im - other.im)

    def __mul__(self, other):
        return Gaussian(self.re * other.re - self.im * other.im,
                        self.re * other.im + self.im * other.re)

    def conjugate(self):
        return Gaussian(self.re, -self.im)

    def __truediv__(self, other):
        norm = other.re**2 + other.im**2
        product = self * other.conjugate()
        return Gaussian(product.re / norm, product.im / norm)

    def encode(self):
        for q in (self.re, self.im):
            if abs(q.numerator) >= OUTPUT_LIMIT or q.denominator >= OUTPUT_LIMIT:
                invalid("An output numerator or denominator exceeds 256 digits")
        return [str(self.re), str(self.im)]


ZERO = Gaussian(Fraction(0), Fraction(0))
ONE = Gaussian(Fraction(1), Fraction(0))


def _read(matrix, name, scalar, min_cols=1):
    if not isinstance(matrix, list) or not 1 <= len(matrix) <= MAX_DIM:
        invalid(f"{name} requires 1 through {MAX_DIM} rows")
    if not isinstance(matrix[0], list) or not min_cols <= len(matrix[0]) <= MAX_DIM:
        invalid(f"{name} requires {min_cols} through {MAX_DIM} columns")
    width = len(matrix[0])
    values = []
    for row in matrix:
        if not isinstance(row, list) or len(row) != width:
            invalid(f"{name} must be rectangular")
        entries = []
        for value in row:
            if isinstance(value, list):
                if len(value) != 2:
                    invalid("Complex entries require [real, imaginary]")
                real, imaginary = value
            else:
                real, imaginary = value, 0
            entries.append(Gaussian(scalar(real), scalar(imaginary)))
        values.append(entries)
    return values


def _identity(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def _adjoint(matrix):
    return [[z.conjugate() for z in column] for column in zip(*matrix)]


def _product(a, b):
    columns = list(zip(*b))
    return [[sum((x * y for x, y in zip(row, col)), ZERO) for col in columns] for row in a]


def _difference(a, b):
    return [[x - y for x, y in zip(arow, brow)] for arow, brow in zip(a, b)]


def _reduce(matrix, pivot_width):
    """Gauss-Jordan reduction, leaving any appended right-hand sides unpivoted."""
    rows = [row.copy() for row in matrix]
    pivots = []
    for col in range(pivot_width):
        k = len(pivots)
        pivot = next((i for i in range(k, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        factor = rows[k][col]
        rows[k] = [value / factor for value in rows[k]]
        for i, row in enumerate(rows):
            if i != k and row[col]:
                factor = row[col]
                rows[i] = [x - factor * y for x, y in zip(row, rows[k])]
        pivots.append(col)
        # Bound elimination work even when the final kernel has few entries.
        if any(q.numerator.bit_length() > 4096 or q.denominator.bit_length() > 4096
               for row in rows for z in row for q in (z.re, z.im)):
            invalid("Row reduction exceeds the 4096-bit intermediate limit")
    return rows, pivots


def _kernel_basis(matrix, width):
    rows, pivots = _reduce(matrix, width)
    free = [j for j in range(width) if j not in pivots]
    basis = [[ONE if i == j else ZERO for j in free] for i in range(width)]
    for row, pivot in zip(rows, pivots):
        basis[pivot] = [ZERO - row[j] for j in free]
    return basis, len(pivots)


def _encode(matrix):
    return [[z.encode() for z in row] for row in matrix]


def gram_pairing(gram, marked, transporter=None, probes=None, directions=None, image=None):
    """Measure P*H(Y-F), using either a supplied image or Y=gF."""
    if (transporter is None) == (image is None):
        invalid("Supply exactly one of transporter or image")
    scalar = gaussian_scalar_reader()
    h = _read(gram, "gram", scalar)
    f = _read(marked, "marked", scalar)
    n = len(h)
    p = f if probes is None else _read(probes, "probes", scalar, min_cols=0)
    s = _identity(n) if directions is None else _read(directions, "directions", scalar, min_cols=0)
    if len(h[0]) != n:
        invalid("gram must be square")
    if any(len(m) != n for m in (f, p, s)):
        invalid("marked, probes, and directions must have the same row count as gram")
    if h != _adjoint(h):
        invalid("gram must equal its conjugate transpose")

    isometry_defect = preserves_form = transporter_rank = transporter_invertible = is_isometry = None
    if transporter is None:
        y = _read(image, "image", scalar)
        if len(y) != n or len(y[0]) != len(f[0]):
            invalid("image must have the same shape as marked")
    else:
        g = _read(transporter, "transporter", scalar)
        if len(g) != n or len(g[0]) != n:
            invalid("transporter must have the same shape as gram")
        y = _product(g, f)
        isometry_defect = _difference(_product(_adjoint(g), _product(h, g)), h)
        _, transporter_pivots = _reduce(g, n)
        transporter_rank = len(transporter_pivots)
        preserves_form = not any(any(row) for row in isometry_defect)
        transporter_invertible = transporter_rank == n
        is_isometry = preserves_form and transporter_invertible
    d = _difference(y, f)
    hd = _product(h, d)
    measured = _product(_adjoint(p), hd)
    direction_probe = _product(_adjoint(p), _product(h, s))
    width = len(s[0])
    augmented, pivots = _reduce([a + b for a, b in zip(s, d)], width)
    if len(pivots) != width:
        invalid("directions must have linearly independent columns")
    basis, rank = _kernel_basis(direction_probe, width)
    columns = []
    for j in range(len(f[0])):
        moved = any(row[j] for row in d)
        detected = any(row[j] for row in measured)
        columns.append(dict(column=j, moved=moved, detected=detected,
                            in_probe_kernel=not detected,
                            in_ambient_radical=not any(row[j] for row in hd),
                            in_directions=not any(row[width+j] for row in augmented[width:])))
    first = next((col["column"] for col in columns if col["moved"]), None)
    detects = any(col["detected"] for col in columns)
    result = dict(
        standing="Exact finite Gaussian-rational Gram-pairing calculation",
        kind="gram_pairing", input_mode="image" if transporter is None else "transporter",
        dimensions=dict(ambient=n, marked_columns=len(f[0]), probes=len(p[0]), directions=width),
        residual=_encode(d), pairing_defect=_encode(measured),
        marked_pairing_defect=_encode(_product(_adjoint(f), hd)),
        isometry_defect=None if isometry_defect is None else _encode(isometry_defect),
        preserves_form=preserves_form, transporter_rank=transporter_rank,
        transporter_invertible=transporter_invertible,
        is_isometry=is_isometry,
        moves_marked=first is not None, pairing_detects_movement=detects,
        residual_in_pairing_kernel=not detects, first_moved_column=first,
        first_moved_residual=None if first is None else [row[first].encode() for row in d],
        direction_probe_matrix=_encode(direction_probe),
        direction_rank=rank, direction_nullity=width-rank, separates_directions=rank == width,
        direction_kernel_basis=_encode(basis), ambient_kernel_basis=_encode(_product(s, basis)),
        residual_in_directions=all(col["in_directions"] for col in columns), columns=columns,
    )
    if len(json.dumps(result, separators=(",", ":"))) > MAX_OUTPUT_BYTES:
        invalid("The encoded output exceeds 256 KiB")
    return result
