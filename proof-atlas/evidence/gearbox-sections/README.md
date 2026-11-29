# Where the gearbox and Stepanov walks meet

At B = 1 the prime-phase polynomial D is the sum of the Möbius lifts through the cutoff X. Giving every prime the same phase produces the diagonal polynomial. At 720 it is z⁴(z−1)³, with a triple zero at alignment. The fourth moment H(X) integrates |D|⁴ over the independent prime phases. [Diagonal lift in Lean](https://github.com/hypatiaa/FVLT/blob/5310311943545a906ed628533adb97c8306c4d7b/Lean/projects/mobius-lift-diagonal/MobiusLiftDiagonal.lean#L40) · [Fourth moment in Lean](https://github.com/hypatiaa/FVLT/blob/4d036b4b8de393c926bf6c7b6f32085282c2858f/Lean/projects/fourth-moment-signed-rows/PhaseGram.lean#L10)

## Which sections the teeth reach

Read the two integer teeth (Nt₁−t₂, Nt₁+t₂) modulo d as rotation addresses (a,b). A Jacobi mode (j,k) sees exponent Nt₁(j+k)+t₂(k−j). Its spectral base acquires the corresponding d-th root of unity. Coefficients add when their rotated bases coincide. At d=9, (j,k)=(3,6) reads only 3t₂, while other modes can still read the center. [Original tooth definitions](https://github.com/hypatiaa/FVLT/blob/7a87c7f2698b49f3b8790bf322fa51166f9a1e37/Lean/theorems/FVLTGearboxV1.lean#L15)

| Gearbox N | Distinct sections modulo 9 | Positive coefficients at X=16 | At 17 | At 18 |
|---:|---:|---:|---:|---:|
| 9 | 9 | 0 | 0 | 28 |
| 6 | 27 | 0 | 0 | 24 |
| 2 | 81 | 0 | 0 | 0 |

## The coefficient at base 1

Over F₁₉, support the lifts on residues 1 through X and pull them back by the field norm. Divide the four-vertex remainder by the squared norm-fibre size. The constant character is fixed by every rotation. Exact enumeration also checks that the collected coefficient at base 1 is −H(X)/324 on each tested line. At X=16 this is −2203319512579/1314825712200. With the full order-nine average, all 151 occupied bases have negative coefficients for every integer X from 1 through 18. These cutoffs exhaust the nonzero labels in this field.

Run [verify.py](verify.py) with Python 3. It checks exact cyclotomic coefficients, the reachable-section averages, and direct field counts in extension degrees 1–3 at X=16 and 18. The calculations come from the November 28 field-norm and Eisenstein section studies.

## The open estimate

To carry this calculation to RH, one sufficient step is a uniform upper bound H(X) ≤ Cε X^(2+ε) for every ε>0 and all X≥1. A route using larger fields would have to retain the identified moment, account for its normalization, and bound its magnitude with constants uniform in X. A common sign on a finite list of coefficients gives no such magnitude estimate. Cauchy–Schwarz on the prime-phase probability measure gives (E|D|²)² ≤ H(X). Lean also proves that this fourth-moment growth condition at B=1 is equivalent to RH. [Fourth-moment equivalence](https://github.com/hypatiaa/FVLT/blob/4d036b4b8de393c926bf6c7b6f32085282c2858f/Lean/projects/fourth-moment-signed-rows/FourthMomentRH.lean#L91)
