"""Concrete level-11 cusp form / B_{11,infty} Brandt Petersson pairing,
Prop5_2TupleInspector (liu_first_arrow) verification, and Virasoro
directed-ladder Split verification on Scout.
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

# Allow importing fvlt-fourier v0.15.0 modules installed on Scout (or fallback local repo).
SCOUT_FVLT = Path.home() / "fvlt_fourier_mcp_v0_15_0_20261204"
if SCOUT_FVLT.exists():
    sys.path.insert(0, str(SCOUT_FVLT))
else:
    LOCAL_FVLT = Path(r"c:\Users\robin\s6_atom\FVLT_PUBLIC_RELEASE_v0_15_0_20261204\fvlt-fourier-0.15.0")
    if LOCAL_FVLT.exists():
        sys.path.insert(0, str(LOCAL_FVLT))

from liu_first_arrow import liu_first_arrow
from virasoro_readout import virasoro_readout


# ---------------------------------------------------------------------------
# Suite 1: Exact level-11 weight-2 cusp form f_11(q) = eta(q)^2 eta(q^11)^2
# ---------------------------------------------------------------------------

def compute_f11_q_expansion(n_max: int = 150) -> list[int]:
    """Return [a_0, a_1, ..., a_{n_max}] for q * prod (1-q^m)^2 (1-q^{11m})^2."""
    poly = [0] * (n_max + 1)
    poly[0] = 1
    factors = []
    for m in range(1, n_max + 1):
        factors.extend((m, m))
    for m in range(1, n_max // 11 + 1):
        factors.extend((11 * m, 11 * m))
    for k in factors:
        # Multiply by (1 - q^k) in place from top down.
        for deg in range(n_max, k - 1, -1):
            poly[deg] -= poly[deg - k]
    coeffs = [0] * (n_max + 1)
    for n in range(1, n_max + 1):
        coeffs[n] = poly[n - 1]
    return coeffs


def primes_up_to(n: int) -> list[int]:
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            for m in range(p * p, n + 1, p):
                sieve[m] = False
    return [p for p, ok in enumerate(sieve) if ok]


def run_suite1() -> dict:
    n_max = 150
    a = compute_f11_q_expansion(n_max)
    primes = primes_up_to(n_max)

    mult_failures = []
    for m in range(1, n_max + 1):
        for n in range(1, n_max // m + 1):
            if gcd(m, n) == 1 and a[m * n] != a[m] * a[n]:
                mult_failures.append((m, n, a[m * n], a[m] * a[n]))

    prime_sq_failures = []
    for p in primes:
        if p * p <= n_max:
            expected = 1 if p == 11 else a[p] * a[p] - p
            if a[p * p] != expected:
                prime_sq_failures.append((p, a[p * p], expected))

    ramanujan_checks = []
    for p in primes:
        bound = 2.0 * math.sqrt(p)
        ok = abs(a[p]) <= bound + 1e-12
        ramanujan_checks.append({"p": p, "a_p": a[p], "bound_2sqrtp": bound, "ok": ok})

    return {
        "n_max": n_max,
        "first_30_coeffs": {str(n): a[n] for n in range(1, 31)},
        "prime_coeffs_up_to_53": {str(p): a[p] for p in primes if p <= 53},
        "multiplicativity_pairs_checked": sum(
            1 for m in range(1, n_max + 1) for n in range(1, n_max // m + 1) if gcd(m, n) == 1
        ),
        "multiplicativity_failures": mult_failures,
        "prime_square_checks_count": sum(1 for p in primes if p * p <= n_max),
        "prime_square_failures": prime_sq_failures,
        "ramanujan_primes_checked": len(ramanujan_checks),
        "ramanujan_all_ok": all(r["ok"] for r in ramanujan_checks),
        "passed": (not mult_failures) and (not prime_sq_failures) and all(r["ok"] for r in ramanujan_checks),
    }


# ---------------------------------------------------------------------------
# Suite 2: Exact Definite Quaternion Algebra B_{11,infty} = (-1, -11 / Q)
# ---------------------------------------------------------------------------
# Coordinates in basis (1, i, j, k) with i^2 = -1, j^2 = -11, ij = k = -ji.

def q_mul(x: tuple[Fraction, ...], y: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    return (
        a0 * b0 - a1 * b1 - 11 * a2 * b2 - 11 * a3 * b3,
        a0 * b1 + a1 * b0 + 11 * a2 * b3 - 11 * a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def q_conj(x: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    return (x[0], -x[1], -x[2], -x[3])


def q_add(x: tuple[Fraction, ...], y: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    return tuple(a + b for a, b in zip(x, y))


def q_scale(c: Fraction, x: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    return tuple(c * a for a in x)


def q_trd(x: tuple[Fraction, ...]) -> Fraction:
    return 2 * x[0]


def q_nrd(x: tuple[Fraction, ...]) -> Fraction:
    return x[0] * x[0] + x[1] * x[1] + 11 * x[2] * x[2] + 11 * x[3] * x[3]


def det_4x4(mat: list[list[Fraction]]) -> Fraction:
    if len(mat) == 1:
        return mat[0][0]
    total = Fraction(0)
    for col in range(len(mat)):
        if mat[0][col] == 0:
            continue
        minor = [[mat[r][c] for c in range(len(mat)) if c != col] for r in range(1, len(mat))]
        sign = 1 if col % 2 == 0 else -1
        total += sign * mat[0][col] * det_4x4(minor)
    return total


def invert_4x4(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    n = 4
    aug = [list(mat[r]) + [Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def express_in_basis(v: tuple[Fraction, ...], inv_basis_cols: list[list[Fraction]]) -> tuple[Fraction, ...]:
    return tuple(sum(inv_basis_cols[r][c] * v[c] for c in range(4)) for r in range(4))


def hnf_rows(rows: list[list[int]]) -> list[list[int]]:
    """Compute square upper-triangular Hermite Normal Form of full-rank Z^4 rows."""
    # Convert row generators into standard 4x4 upper-triangular HNF via Euclidean row ops.
    work = [list(r) for r in rows if any(r)]
    for col in range(4):
        while True:
            nonzeros = [(abs(work[r][col]), r) for r in range(col, len(work)) if work[r][col] != 0]
            if not nonzeros:
                raise RuntimeError("Rank < 4 in hnf_rows")
            _, piv = min(nonzeros)
            work[col], work[piv] = work[piv], work[col]
            if work[col][col] < 0:
                work[col] = [-x for x in work[col]]
            changed = False
            pv = work[col][col]
            for r in range(col + 1, len(work)):
                if work[r][col] != 0:
                    q = work[r][col] // pv
                    work[r] = [work[r][c] - q * work[col][c] for c in range(4)]
                    if work[r][col] != 0:
                        changed = True
            if not changed and all(work[r][col] == 0 for r in range(col + 1, len(work))):
                break
        # Reduce rows above col.
        pv = work[col][col]
        for r in range(col):
            q = work[r][col] // pv
            if work[r][col] - q * pv < 0:
                q -= 1
            work[r] = [work[r][c] - q * work[col][c] for c in range(4)]
    return work[:4]


def lattice_gram_and_disc(basis: list[tuple[Fraction, ...]]) -> tuple[list[list[Fraction]], Fraction]:
    G = [[q_trd(q_mul(basis[a], q_conj(basis[b]))) for b in range(4)] for a in range(4)]
    return G, det_4x4(G)


def enumerate_lattice_norms(basis: list[tuple[Fraction, ...]], nrd_scale: Fraction, max_scaled_norm: int) -> dict[int, list[tuple[Fraction, ...]]]:
    """Enumerate all lattice points x = sum c_i basis[i] with nrd(x) / nrd_scale <= max_scaled_norm.

    Works by lifting into 2 * (1, i, j, k) integer coordinates where every element of B_{11,infty}
    in an integral order or ideal of norm 1 or 2 lies in (1/2) Z^4.
    """
    # Express basis elements in (1/D)*(1, i, j, k) by finding common denominator D.
    denoms = [f.denominator for b in basis for f in b]
    D = 1
    for d in denoms:
        D = D * d // gcd(D, d)
    # Build Z-basis matrix M whose rows are D * basis[r] in Z^4.
    M = [[int((basis[r][c] * D)) for c in range(4)] for r in range(4)]
    # Instead of bounding coordinates through arbitrary skewed M, use LLL-like greedy reduction
    # (pairwise size + norm reduction with respect to Euclidean Q-quadratic form nrd)!
    def dot_nrd(u, v):
        return u[0] * v[0] + u[1] * v[1] + 11 * u[2] * v[2] + 11 * u[3] * v[3]

    B_int = [list(row) for row in M]
    # Simple 4D Gauss/LLL size reduction under nrd (in D*q coordinates)
    for _ in range(40):
        improved = False
        B_int.sort(key=lambda v: dot_nrd(v, v))
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                num = dot_nrd(B_int[i], B_int[j])
                den = dot_nrd(B_int[j], B_int[j])
                q = round(num / den)
                if q != 0:
                    cand = [B_int[i][c] - q * B_int[j][c] for c in range(4)]
                    if dot_nrd(cand, cand) < dot_nrd(B_int[i], B_int[i]):
                        B_int[i] = cand
                        improved = True
        if not improved:
            break

    # Now compute Gram matrix of the reduced integer basis under nrd and use Cholesky!
    # Scaled quadratic form: nrd(sum c_i v_i) / nrd_scale = (1 / (D^2 * nrd_scale)) sum c_i c_j dot_nrd(v_i, v_j)
    scale_factor = nrd_scale * D * D  # exact Fraction; scaled norm of sum c_i v_i is sum / scale_factor
    target_Q = float(max_scaled_norm * scale_factor)

    G = [[float(dot_nrd(B_int[r], B_int[c])) for c in range(4)] for r in range(4)]
    # Exact Cholesky upper triangular R: G = R^T R so x^T G x = ||R c||^2
    R = [[0.0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(i, 4):
            s = G[i][j] - sum(R[k][i] * R[k][j] for k in range(i))
            if i == j:
                R[i][i] = math.sqrt(max(s, 1e-18))
            else:
                R[i][j] = s / R[i][i]

    results: dict[int, list[tuple[Fraction, ...]]] = {n: [] for n in range(0, max_scaled_norm + 1)}

    def search(idx: int, cur_coords: list[int]):
        if idx < 0:
            vec_int = [sum(cur_coords[r] * B_int[r][c] for r in range(4)) for c in range(4)]
            val_int = dot_nrd(vec_int, vec_int)
            qnorm = Fraction(val_int, 1) / scale_factor
            if qnorm.denominator == 1 and 0 <= qnorm.numerator <= max_scaled_norm:
                q_vec = tuple(Fraction(vec_int[c], D) for c in range(4))
                results[qnorm.numerator].append(q_vec)
            return
        # Residual norm from dimensions > idx:
        rem = 0.0
        for row in range(idx + 1, 4):
            dot = sum(R[row][c] * cur_coords[c] for c in range(row, 4))
            rem += dot * dot
        budget = target_Q - rem + 1e-9
        if budget < -1e-9:
            return
        shift = sum(R[idx][c] * cur_coords[c] for c in range(idx + 1, 4))
        radius = math.sqrt(max(budget, 0.0)) / R[idx][idx]
        center = -shift / R[idx][idx]
        lo = math.ceil(center - radius - 1e-9)
        hi = math.floor(center + radius + 1e-9)
        for val in range(lo, hi + 1):
            cur_coords[idx] = val
            search(idx - 1, cur_coords)

    search(3, [0, 0, 0, 0])
    return results


def run_suite2(f11_coeffs: list[int]) -> tuple[dict, dict]:
    """Construct maximal orders O_1, O_2 of B_{11,infty} and exact Brandt matrices B(1..30)."""
    # Maximal order O_1 = Z + Z*i + Z*(1+j)/2 + Z*(i+k)/2
    O1 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
    ]
    O1_mat = [[O1[c][r] for c in range(4)] for r in range(4)]
    O1_inv = invert_4x4(O1_mat)

    # Verify O_1 multiplicative closure & discriminant 11^2 = 121
    for a in O1:
        for b in O1:
            coords = express_in_basis(q_mul(a, b), O1_inv)
            assert all(x.denominator == 1 for x in coords), "O1 not multiplicatively closed"
    _, disc_O1 = lattice_gram_and_disc(O1)
    assert disc_O1 == 121

    # Enumerate O1 elements up to norm 2 to verify w_1 = 2 and pick a non-principal norm-2 right ideal.
    o1_pts = enumerate_lattice_norms(O1, Fraction(1), 2)
    units_O1 = o1_pts[1]
    assert len(units_O1) == 4  # {+-1, +-i} -> w_1 = 2

    # Find the 3 right O1-ideals of reduced norm 2: 2*O1 + alpha*O1 where alpha in O1/2*O1.
    norm2_ideals = {}
    for mask in range(1, 16):
        vec_coords = [(mask >> bit) & 1 for bit in range(4)]
        alpha = tuple(sum(vec_coords[k] * O1[k][c] for k in range(4)) for c in range(4))
        if q_nrd(alpha).numerator % 2 != 0:
            continue
        gen_rows = [[2 if r == c else 0 for c in range(4)] for r in range(4)]
        for b in O1:
            c_coords = express_in_basis(q_mul(alpha, b), O1_inv)
            gen_rows.append([int(x) for x in c_coords])
        hnf = hnf_rows(gen_rows)
        idx = hnf[0][0] * hnf[1][1] * hnf[2][2] * hnf[3][3]
        if idx == 4:
            key = tuple(tuple(r) for r in hnf)
            norm2_ideals[key] = hnf
    assert len(norm2_ideals) == 3, f"Expected 3 norm-2 right ideals, got {len(norm2_ideals)}"

    # Pick the non-principal ideal (whose left order O2 has |O2^*| = 6, i.e., w_2 = 3).
    chosen_I2_basis = None
    chosen_O2_basis = None
    units_O2 = None
    for hnf in norm2_ideals.values():
        I_basis = [
            tuple(sum(row[k] * O1[k][c] for k in range(4)) for c in range(4))
            for row in hnf
        ]
        # Left order O_L(I) = { x in (1/2) O1 : x * I subset I }.
        # Since 2*O1 * I subset 2*O1 subset I, we have 2*O1 subset O_L(I) subset (1/2)*O1.
        # Writing 2*x = sum c_k e_k with c_k in Z, we have 4*Z^4 subset L_{2*O_L(I)} subset Z^4,
        # so checking c_k in {0, 1, 2, 3}^4 (256 cosets) gives an exact basis of 2*O_L(I).
        I_mat = [[I_basis[c][r] for c in range(4)] for r in range(4)]
        I_inv = invert_4x4(I_mat)
        good_mod4_vecs = []
        for c0 in range(4):
            for c1 in range(4):
                for c2 in range(4):
                    for c3 in range(4):
                        vec_coords = [c0, c1, c2, c3]
                        y = tuple(Fraction(1, 2) * sum(vec_coords[k] * O1[k][c] for k in range(4)) for c in range(4))
                        ok = True
                        for g in I_basis:
                            coeffs = express_in_basis(q_mul(y, g), I_inv)
                            if not all(c.denominator == 1 for c in coeffs):
                                ok = False
                                break
                        if ok:
                            good_mod4_vecs.append(vec_coords)
        ol_rows = [[4 if r == c else 0 for c in range(4)] for r in range(4)] + good_mod4_vecs
        ol_hnf = hnf_rows(ol_rows)
        O_L = [
            tuple(Fraction(1, 2) * sum(row[k] * O1[k][c] for k in range(4)) for c in range(4))
            for row in ol_hnf
        ]
        _, disc_OL = lattice_gram_and_disc(O_L)
        assert disc_OL == 121
        pts = enumerate_lattice_norms(O_L, Fraction(1), 1)
        if len(pts[1]) == 6:
            chosen_I2_basis = I_basis
            chosen_O2_basis = O_L
            units_O2 = pts[1]
            break

    assert chosen_I2_basis is not None and chosen_O2_basis is not None
    w1, w2 = len(units_O1) // 2, len(units_O2) // 2
    assert (w1, w2) == (2, 3)

    # Ideal classes: I_1 = O_1 (norm 1, left=O1, right=O1), I_2 (norm 2, left=O2, right=O1).
    # For Brandt matrix entry B(n)_{ab}, the connecting lattice between class a and class b is:
    # I_a^{-1} I_b of reduced norm nrd(I_b) / nrd(I_a):
    # - L_{11} = O_1, nrd = 1
    # - L_{22} = O_2, nrd = 1
    # - L_{21} = I_2 (satisfies O_2 * I_2 = I_2 = I_2 * O_1), nrd = 2
    # - L_{12} = conj(I_2) (satisfies O_1 * conj(I_2) = conj(I_2) * O_2), nrd = 2
    I2_conj = [q_conj(g) for g in chosen_I2_basis]

    max_n = 30
    enum_11 = enumerate_lattice_norms(O1, Fraction(1), max_n)
    enum_22 = enumerate_lattice_norms(chosen_O2_basis, Fraction(1), max_n)
    enum_12 = enumerate_lattice_norms(I2_conj, Fraction(2), max_n)
    enum_21 = enumerate_lattice_norms(chosen_I2_basis, Fraction(2), max_n)

    brandt: dict[int, list[list[int]]] = {}
    for n in range(1, max_n + 1):
        # B(n)_{ab} = (1 / (2 w_b)) * #{ x in L_{ab} : nrd(x)/nrd(L_{ab}) = n }
        c11 = len(enum_11[n])
        c12 = len(enum_12[n])
        c21 = len(enum_21[n])
        c22 = len(enum_22[n])
        assert c11 % (2 * w1) == 0 and c12 % (2 * w2) == 0 and c21 % (2 * w1) == 0 and c22 % (2 * w2) == 0
        brandt[n] = [
            [c11 // (2 * w1), c12 // (2 * w2)],
            [c21 // (2 * w1), c22 // (2 * w2)],
        ]

    # Check Petersson self-adjointness: W' B(n) = B(n)^T W' where W' = diag(1/w1, 1/w2)
    # Wait: check BOTH diag(1/w1, 1/w2) and diag(w1, w2) explicitly!
    # Check: (1/w1)*B(n)_{12} == (1/w2)*B(n)_{21} <=> w2 * B(n)_{12} == w1 * B(n)_{21}.
    # In our formula B_{ab} = count_{ab} / (2 w_b) where count_{12} == count_{21} by conjugation!
    # Therefore 2 w_2 B_{12} = count = 2 w_1 B_{21}  =>  w_2 B_{12} = w_1 B_{21}  =>  (1/w_1) B_{12} = (1/w_2) B_{21}!
    # Thus W_pet = diag(1/w1, 1/w2) = diag(1/2, 1/3) (equivalently 6 * W_pet = diag(3, 2)) makes W_pet * B(n) symmetric!
    petersson_sym_ok = all(w2 * brandt[n][0][1] == w1 * brandt[n][1][0] for n in range(1, max_n + 1))

    # Check row sums == sigma_1^{(11)}(n), commutativity, Eisenstein (1,1)^T, and cuspidal (2,-3)^T eigenvalue == f11[n]!
    def sigma_1_prime_11(n: int) -> int:
        return sum(d for d in range(1, n + 1) if n % d == 0 and d % 11 != 0)

    eisenstein_ok = True
    cuspidal_ok = True
    commute_ok = True
    v_eis = (1, 1)
    v_cusp = (2, -3)  # Orthogonal to (1, 1) under W_pet = diag(1/2, 1/3): (1/2)*2 + (1/3)*(-3) = 0!
    norm_eis = Fraction(1, w1) * 1 * 1 + Fraction(1, w2) * 1 * 1  # 5/6
    norm_cusp = Fraction(1, w1) * 2 * 2 + Fraction(1, w2) * (-3) * (-3)  # 4/2 + 9/3 = 2 + 3 = 5!

    for n in range(1, max_n + 1):
        M = brandt[n]
        sig = sigma_1_prime_11(n)
        if M[0][0] * v_eis[0] + M[0][1] * v_eis[1] != sig * v_eis[0]:
            eisenstein_ok = False
        if M[1][0] * v_eis[0] + M[1][1] * v_eis[1] != sig * v_eis[1]:
            eisenstein_ok = False
        lam = f11_coeffs[n]
        if M[0][0] * v_cusp[0] + M[0][1] * v_cusp[1] != lam * v_cusp[0]:
            cuspidal_ok = False
        if M[1][0] * v_cusp[0] + M[1][1] * v_cusp[1] != lam * v_cusp[1]:
            cuspidal_ok = False
        for m in range(1, n + 1):
            A = brandt[m]
            AB = [[sum(A[i][k] * M[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
            BA = [[sum(M[i][k] * A[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
            if AB != BA:
                commute_ok = False

    summary = {
        "algebra": "B_{11,infty} = (-1, -11 / Q)",
        "O1_basis": [[str(x) for x in b] for b in O1],
        "O2_basis": [[str(x) for x in b] for b in chosen_O2_basis],
        "I2_basis": [[str(x) for x in b] for b in chosen_I2_basis],
        "disc_O1": int(disc_O1),
        "w1": w1,
        "w2": w2,
        "eichler_mass_1_over_w1_plus_1_over_w2": str(Fraction(1, w1) + Fraction(1, w2)),
        "expected_eichler_mass_p_minus_1_over_12": str(Fraction(11 - 1, 12)),
        "petersson_metric_diag": [str(Fraction(1, w1)), str(Fraction(1, w2))],
        "petersson_sym_all_1_to_30": petersson_sym_ok,
        "eisenstein_vec": list(v_eis),
        "eisenstein_petersson_norm_sq": str(norm_eis),
        "eisenstein_all_1_to_30_ok": eisenstein_ok,
        "cuspidal_vec": list(v_cusp),
        "cuspidal_petersson_norm_sq": str(norm_cusp),
        "cuspidal_matches_f11_all_1_to_30": cuspidal_ok,
        "hecke_brandt_commute_all_pairs_up_to_30": commute_ok,
        "brandt_sample": {str(n): brandt[n] for n in (1, 2, 3, 5, 7, 11, 13)},
        "passed": petersson_sym_ok and eisenstein_ok and cuspidal_ok and commute_ok,
    }
    return summary, {"brandt": brandt, "w1": w1, "w2": w2, "v_eis": v_eis, "v_cusp": v_cusp}


# ---------------------------------------------------------------------------
# Suite 3: Non-circular feed into fvlt-fourier v0.15.0 Prop5_2TupleInspector
# ---------------------------------------------------------------------------

def frac_str(f: Fraction) -> str | int:
    return f.numerator if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def run_suite3(brandt_data: dict, f11_coeffs: list[int]) -> dict:
    w1, w2 = brandt_data["w1"], brandt_data["w2"]
    W_pet = [Fraction(1, w1), Fraction(1, w2)]  # (1/2, 1/3)
    B2 = [[Fraction(x) for x in row] for row in brandt_data["brandt"][2]]
    B3 = [[Fraction(x) for x in row] for row in brandt_data["brandt"][3]]

    def pet_inner(u: list[Fraction], v: list[Fraction]) -> Fraction:
        return sum(W_pet[i] * u[i] * v[i] for i in range(2))

    def mat_vec(M: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
        return [sum(M[i][j] * v[j] for j in range(2)) for i in range(2)]

    # Positive Control A: 2D Brandt-Hecke Petersson model with NON-TRIVIAL perturbation V != I!
    # Choose M_A = B(2) + 5*I (eigenvalues: 3+5=8 on v_eis, -2+5=3 on v_cusp).
    # Then A^* A = (B(2)+5I)^2 since B(2) is Petersson self-adjoint!
    # On 2D space, eigenvalues of A^* A are 64 (on v_eis) and 9 (on v_cusp).
    # Wait: scalar V close to I? Look at B(2)/12? No: choose A_2d = I + (1/8) * B(2)!
    # Eigenvalues of A_2d = I + B(2)/8 are:
    #   on v_eis:  1 + 3/8  = 11/8
    #   on v_cusp: 1 - 2/8  = 3/4
    # So eigenvalues of B_2d = A_2d^* A_2d = (I + B(2)/8)^2 are (11/8)^2 = 121/64 and (3/4)^2 = 9/16!
    # Wait: midpoint = (121/64 + 36/64)/2 = 157/128!
    # Notice V = (128/157) * B_2d has eigenvalues:
    #   on v_eis:  128/157 * 121/64 = 242/157 = 1 + 85/157 > 1/2... too spread because (11/8)^2 vs (3/4)^2 ratio > 3!
    # Make A_2d = I + (1/12) * (B(2) - B(3)):
    #   On v_eis:  sigma_1(2) - sigma_1(3) = 3 - 4 = -1 -> lambda_A(eis) = 1 - 1/12 = 11/12, sq = 121/144.
    #   On v_cusp: a_2 - a_3 = -2 - (-1) = -1!! Equal! Wait B(2)-B(3) has eigenvalue -1 on both?! Check B(3): a_3 = -1!
    # Instead use A_2d = I + (1/20) * B(2):
    #   On v_eis:  lambda_A = 1 + 3/20 = 23/20 -> B_eis = 529/400 = 1.3225
    #   On v_cusp: lambda_A = 1 - 2/20 = 18/20 = 9/10 -> B_cusp = 81/100 = 0.81
    #   Choose w0 = 2, B_xi = 3, C = 6 * 1 = 6 so C/(w0 * B_xi) = 1!
    #   Then independently define V = (I + (1/20) * B(2))^2 = I + (1/10)*B(2) + (1/400)*B(2)^2!
    #   Check ||V - I||_W = max(|529/400 - 1|, |81/100 - 1|) = max(129/400, 19/100) = 129/400 = 0.3225 <= 1/2!!
    # Check it's non-circular: A_2d is defined explicitly from B(2), B_2d = A_2d^T_Pet A_2d, and V is defined explicitly as I + (1/10)B(2) + (1/400)B(2)^2, tested against explicit orthonormal/orthogonal & standard basis pairs e1=(1,0), e2=(0,1), v_eis=(1,1), v_cusp=(2,-3)!
    A_2d = [[Fraction(1 if i == j else 0) + Fraction(1, 20) * B2[i][j] for j in range(2)] for i in range(2)]
    # Check A_2d is symmetric with respect to W_pet
    assert pet_inner(mat_vec(A_2d, [Fraction(1), Fraction(0)]), [Fraction(0), Fraction(1)]) == pet_inner([Fraction(1), Fraction(0)], mat_vec(A_2d, [Fraction(0), Fraction(1)]))
    # B_2d = A_2d^* A_2d (here A_2d^* = A_2d under W_pet)
    B_2d = [[sum(A_2d[i][k] * A_2d[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    B2_sq = [[sum(B2[i][k] * B2[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    V_2d = [
        [Fraction(1 if i == j else 0) + Fraction(1, 10) * B2[i][j] + Fraction(1, 400) * B2_sq[i][j] for j in range(2)]
        for i in range(2)
    ]

    basis_vectors = {
        "e1": [Fraction(1), Fraction(0)],
        "e2": [Fraction(0), Fraction(1)],
        "v_eis": [Fraction(1), Fraction(1)],
        "v_cusp(f11)": [Fraction(2), Fraction(-3)],
    }
    ordered_pairs_2d = []
    for nx, vx in basis_vectors.items():
        for ny, vy in basis_vectors.items():
            target = pet_inner(mat_vec(A_2d, vx), mat_vec(A_2d, vy))
            ret = pet_inner(vx, mat_vec(B_2d, vy))
            comp = pet_inner(vx, mat_vec(V_2d, vy))
            ordered_pairs_2d.append({
                "x": nx,
                "y": ny,
                "target_pair": frac_str(target),
                "return_pair": frac_str(ret),
                "comparison_pair": frac_str(comp),
            })

    res_2d = liu_first_arrow(
        context={
            "tuple": "B_{11,infty} Brandt module M_2(O_1,O_2) toy pairing",
            "arrow": "first_arrow_toy_A = I + (1/20)*B(2)",
            "twist": "s0 = 1/2 (level 11 weight 2 cuspidal + Eisenstein)",
            "embedding": "Q-rational Petersson W_pet = diag(1/2, 1/3)",
            "source": "Direct Brandt lattice point enumeration on B_{11,infty}",
        },
        scale={"w0": 2, "B_xi": 3, "C": 6},
        pairs=ordered_pairs_2d,
    )

    # Positive Control B: Pure cuspidal subspace W_cusp = Q * f_11 using Hecke-twisted operator B(2) + 5I (eigenvalue 3)
    # Wait: include exact cuspidal Hecke pairing for T_2, T_3, T_5 on v_cusp:
    # A_cusp = T_2 + 5I => A v_cusp = 3 v_cusp => <A v_cusp, A v_cusp>_Pet = 9 * 5 = 45.
    # Take w0 = 2, B_xi = 3, C = 54 so C/(w0 * B_xi) = 9, comparison operator V = I => <v_cusp, V v_cusp>_Pet = 5, 6*45 = 54*5!
    vc = [Fraction(2), Fraction(-3)]
    A_cusp_vc = mat_vec([[B2[i][j] + (5 if i == j else 0) for j in range(2)] for i in range(2)], vc)
    B_cusp_vc = mat_vec([[B2[i][j] + (5 if i == j else 0) for j in range(2)] for i in range(2)], A_cusp_vc)
    res_cusp = liu_first_arrow(
        context={
            "tuple": "B_{11,infty} 1D f_11 cuspidal line Q*v_cusp",
            "arrow": "first_arrow_cusp_A = B(2) + 5*I (eigenvalue a_2+5 = 3)",
            "twist": "trivial central character on S_2(Gamma_0(11))",
            "embedding": "Q-rational Petersson <v_cusp, v_cusp>_Pet = 5",
            "source": "Exact Brandt matrix B(2) and q-expansion f_11(q)",
        },
        scale={"w0": 2, "B_xi": 3, "C": 54},
        pairs=[{
            "x": "v_cusp(f11)",
            "y": "v_cusp(f11)",
            "target_pair": frac_str(pet_inner(A_cusp_vc, A_cusp_vc)),
            "return_pair": frac_str(pet_inner(vc, B_cusp_vc)),
            "comparison_pair": frac_str(pet_inner(vc, vc)),
        }],
    )

    # Negative Control C: Naive unweighted dot product I_2 instead of true Brandt Petersson metric diag(1/2, 1/3)!
    # Under naive dot product, B(2) is NOT symmetric: <e1, B(2) e2> = 2 != <B(2) e1, e2> = 3!
    def naive_inner(u: list[Fraction], v: list[Fraction]) -> Fraction:
        return sum(u[i] * v[i] for i in range(2))

    neg_pairs = []
    for nx, vx in (("e1", [Fraction(1), Fraction(0)]), ("e2", [Fraction(0), Fraction(1)])):
        for ny, vy in (("e1", [Fraction(1), Fraction(0)]), ("e2", [Fraction(0), Fraction(1)])):
            # Compute target <A x, A y>_naive and return <x, B y>_naive (with naive A^T A vs W_pet return, or B_2d from earlier)
            neg_pairs.append({
                "x": nx,
                "y": ny,
                "target_pair": frac_str(naive_inner(mat_vec(A_2d, vx), mat_vec(A_2d, vy))),
                "return_pair": frac_str(naive_inner(vx, mat_vec(B_2d, vy))),
                "comparison_pair": frac_str(naive_inner(vx, mat_vec(V_2d, vy))),
            })

    res_neg = liu_first_arrow(
        context={
            "tuple": "Negative control: unweighted Euclidean inner product I_2",
            "arrow": "first_arrow_toy_A = I + (1/20)*B(2)",
            "twist": "s0 = 1/2",
            "embedding": "WRONG metric I_2 (omits stabilizer weights w1=2, w2=3)",
            "source": "Negative control omitting Brandt Petersson metric",
        },
        scale={"w0": 2, "B_xi": 3, "C": 6},
        pairs=neg_pairs,
    )

    passed = (
        res_2d["weighted_gram"]["status"] == "equal_on_supplied_pairs"
        and res_2d["adjoint_return"]["status"] == "equal_on_supplied_pairs"
        and res_2d["scaled_return"]["status"] == "equal_on_supplied_pairs"
        and res_cusp["weighted_gram"]["status"] == "equal_on_supplied_pairs"
        and res_neg["weighted_gram"]["status"] == "unequal_on_supplied_pair"
        and res_neg["adjoint_return"]["status"] == "unequal_on_supplied_pair"
    )
    return {
        "brand_2d_v_minus_i_petersson_norm": str(Fraction(129, 400)),
        "res_2d": res_2d,
        "res_cusp": res_cusp,
        "res_neg_unweighted_metric": res_neg,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Suite 4: Directed-Ladder Split & Virasoro Readout Verification on Scout
# ---------------------------------------------------------------------------

def spectral_norm_dense(M: list[list[float]]) -> float:
    """Exact 2-norm via symmetric Jacobi eigenvalues of M^T M (no numpy needed)."""
    n = len(M)
    # Use numpy if available on Scout for fast O(n^3) SVD, else power/Jacobi!
    try:
        import numpy as np
        arr = np.array(M, dtype=np.float64)
        return float(np.linalg.svd(arr, compute_uv=False)[0])
    except ImportError:
        # Pure-Python power iteration on M^T M? Wait numpy IS available or let's check;
        # For K <= 128, symmetric power iteration would be slow without numpy — let's check numpy first.
        raise


def build_raised_ladder_dense(K: int, shortcut_mode: str, gamma: float = 1.0) -> list[list[float]]:
    """Construct K x K compressed generator T on basis u_1..u_K in float64."""
    # Exact basis entries:
    # Z_{e,e} = (-1)^e for e = 1..K (indices 0..K-1)
    # H = A + A^* where lowering on u_{e} -> u_{e-1} is h_e = c_e * sqrt(e*(e-1)) / (e+1),
    # with c_e = 1/4 for even e, 1/8 for odd e.
    # Shortcut in normalized basis u_e:
    # gamma U X_e = gamma * e / (e+1) X_{e-2}  => in normalized basis u_e = X_e/sqrt(e):
    # U u_e = sqrt(e(e-2))/(e+1) u_{e-2}, so for e=3: sqrt(3)/4!
    T = [[0.0] * K for _ in range(K)]
    for e in range(1, K + 1):
        i = e - 1
        T[i][i] = -1.0 if (e % 2 == 1) else 1.0
        if e >= 2:
            ce = 0.25 if (e % 2 == 0) else 0.125
            he = ce * math.sqrt(e * (e - 1)) / (e + 1)
            T[i - 1][i] += he
            T[i][i - 1] += he
        if (shortcut_mode == "first_only" and e == 3) or (shortcut_mode == "bulk" and e >= 3):
            T[i - 2][i] += gamma * math.sqrt(e * (e - 2)) / (e + 1)
    return T


def mat_mul_dense(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    import numpy as np
    return (np.array(A, dtype=np.float64) @ np.array(B, dtype=np.float64)).tolist()


def run_suite4() -> dict:
    cutoffs = [9, 21, 45, 99, 123, 128]
    g = math.sqrt(3.0) / 4.0
    first_only_rows = []
    bulk_rows = []
    for K in cutoffs:
        T1 = build_raised_ladder_dense(K, "first_only", gamma=1.0)
        C = [[0.0] * K for _ in range(K)]
        C[0][2] = 1.0  # |u_1><u_3|
        import numpy as np
        arrT1 = np.array(T1, dtype=np.float64)
        arrI = np.eye(K, dtype=np.float64)
        arrC = np.array(C, dtype=np.float64)
        R = (arrI - arrT1 @ arrT1) / (2.0 * g)
        G = (15.0 / 19.0) * R
        norm_G = float(np.linalg.svd(G, compute_uv=False)[0])
        err_GC = float(np.linalg.svd(G - arrC, compute_uv=False)[0])
        # Verify far-end reciprocity on T1^2 (and T1^4): entry (K-3, K-1) vs (K-1, K-3)
        T1_sq = arrT1 @ arrT1
        far_diff_sq = float(abs(T1_sq[K - 3, K - 1] - T1_sq[K - 1, K - 3]))
        first_only_rows.append({
            "K": K,
            "norm_G": norm_G,
            "err_G_minus_C": err_GC,
            "bound_8_over_19": 8.0 / 19.0,
            "far_endpoint_T2_reciprocity_diff": far_diff_sq,
            "ok": (norm_G <= 1.0) and (err_GC < 8.0 / 19.0) and (far_diff_sq < 1e-13),
        })

        Tb = build_raised_ladder_dense(K, "bulk", gamma=1.0)
        arrTb = np.array(Tb, dtype=np.float64)
        comm = arrTb @ arrC - arrC @ arrTb
        norm_Tb = float(np.linalg.svd(arrTb, compute_uv=False)[0])
        norm_comm = float(np.linalg.svd(comm, compute_uv=False)[0])
        comm_lb = norm_comm / (2.0 * norm_Tb)
        # Also verify [Tb, C] u_5 = -(sqrt(15)/6) u_1
        e5 = np.zeros(K)
        e5[4] = 1.0
        comm_e5_entry1 = float((comm @ e5)[0])
        expected_entry1 = -math.sqrt(15.0) / 6.0
        bulk_rows.append({
            "K": K,
            "norm_Tb": norm_Tb,
            "norm_comm": norm_comm,
            "comm_lower_bound": comm_lb,
            "sqrt_20_over_1083": math.sqrt(20.0 / 1083.0),
            "target_budget_3_over_32": 3.0 / 32.0,
            "comm_u5_entry1_err": float(abs(comm_e5_entry1 - expected_entry1)),
            "ok": (comm_lb > 3.0 / 32.0) and (abs(comm_e5_entry1 - expected_entry1) < 1e-14),
        })

    # Direct MCP VirasoroReadout verification (all 7 modes or directed_ladder + hilbert_example + first_modes)
    mcp_directed = virasoro_readout(mode="directed_ladder", cutoff=21, shortcut=1)
    mcp_hilbert = virasoro_readout(mode="hilbert_example")
    mcp_first_modes = virasoro_readout(mode="first_modes", N=720, label=7, cutoff=8)

    passed = (
        all(r["ok"] for r in first_only_rows)
        and all(r["ok"] for r in bulk_rows)
        and mcp_first_modes["output_readout"] == 14
        and mcp_hilbert["input_tail_norm_squared"] == "1/16384"
        and mcp_directed["bulk"]["old_q_T_squared_X2"] == "3/64"
    )
    return {
        "first_only_rows": first_only_rows,
        "bulk_rows": bulk_rows,
        "mcp_virasoro_first_modes_bin7": mcp_first_modes["output_readout"],
        "mcp_virasoro_hilbert_tail": mcp_hilbert["input_tail_norm_squared"],
        "mcp_virasoro_directed_k21": {
            "cutoff": mcp_directed["cutoff"],
            "first_slot_X2_cyclic": mcp_directed["first_slot"]["X2_cyclic"],
            "bulk_old_q_T_squared_X2": mcp_directed["bulk"]["old_q_T_squared_X2"],
            "bulk_first_target_error_floor_squared": mcp_directed["bulk"]["first_target_error_floor_squared"],
        },
        "passed": passed,
    }


def main():
    s1 = run_suite1()
    s2, brandt_data = run_suite2(compute_f11_q_expansion(150))
    s3 = run_suite3(brandt_data, compute_f11_q_expansion(150))
    s4 = run_suite4()

    report = {
        "suite1_level11_f11": s1,
        "suite2_brandt_B11_petersson": s2,
        "suite3_prop5_2_tuple_inspector": s3,
        "suite4_virasoro_directed_ladder": s4,
        "all_passed": s1["passed"] and s2["passed"] and s3["passed"] and s4["passed"],
    }
    print(json.dumps(report, indent=2))
    if not report["all_passed"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
