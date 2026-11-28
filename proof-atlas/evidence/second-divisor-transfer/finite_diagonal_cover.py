"""Rational bounds for Delta(t) minus the pointwise negative diagonal loss.

Run python finite_diagonal_cover.py with FULL_DIAGONAL.json alongside this file.
All arithmetic is integral until the reported fractions are reduced.
"""
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

SCALE = 720720
K = [sum((n // d) * (SCALE // d) for d in range(1, n + 1)) for n in range(17)]
assert all(SCALE % d == 0 for d in range(1, 17))


def squarefree_mask(limit):
    mask = bytearray(b'\x01') * (limit + 1)
    mask[0] = 0
    for k in range(2, isqrt(limit) + 1):
        square = k * k
        mask[square::square] = bytes(limit // square)
    return mask


def check_window(record):
    B = record['B']
    lo, hi = record['window']
    assert isqrt(lo) == isqrt(hi) == B
    first = B // 4 + 1
    D = B // 2 + 1
    assert hi // (first * first) < len(K) and 9 * D * first > hi
    mask = squarefree_mask(D - 1)
    loss = active = charged = 0
    for a in range(first, D):
        if not mask[a]:
            continue
        active += 1
        aa = a * a
        h = int(3 * a <= B)
        # The two-cutoff envelope is applied before taking the negative part.
        ker = (K[lo // aa] - 2 * K[hi // (2 * aa)] - 2 * h * K[hi // (3 * aa)]
               + K[lo // (4 * aa)] + 2 * h * K[lo // (6 * aa)] + h * K[lo // (9 * aa)])
        max_low_multiple_count = int(6 * D * a <= hi)
        floor_entry = ker - (5 * SCALE // 2) * (1 + h)**2 - (4 * SCALE // 3) * max_low_multiple_count
        if floor_entry < 0:
            loss -= floor_entry
            charged += 1
    delta = record['diagonal_integers'][0]
    remaining = delta * SCALE - loss
    assert remaining > 0
    return dict(B=B, window=[lo, hi], squarefree_second_outer_count=active,
                negative_lower_endpoint_count=charged, scale=SCALE, N2_upper_scaled=loss,
                N2_upper=str(Fraction(loss, SCALE)), delta_lower=delta,
                delta_minus_N2_lower=str(Fraction(remaining, SCALE)),
                delta_minus_N2_integer_lower=remaining // SCALE)


if __name__ == '__main__':
    records = json.loads(Path(__file__).with_name('FULL_DIAGONAL.json').read_text(encoding='utf-8'))
    print(json.dumps([check_window(record) for record in records], indent=2))
