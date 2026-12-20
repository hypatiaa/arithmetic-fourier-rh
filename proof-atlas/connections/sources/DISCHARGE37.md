# The generator and the derivative series of 37a1

20 December 2026 • Nucleus • Lean 4.34.1

The curve is y² + y = x³ − x, with P = (0,0). All results are in FVLT.Curve37. The principal statement is [reduction](Reduction37.lean), with the [full Lean signature](Reduction37.log). This extension builds on the pinned weak BSD replay and the earlier [37a1 package](../BSD_37a1_Paired.zip).

## What is unconditional

* [Canonical37](Canonical37.lean) constructs H(Q) as the limit of the naïve logarithmic height of [2^n]Q divided by 4^n. Mathlib's approximate parallelogram law gives convergence and the exact quadratic law in the limit. This convention uses the entire x-coordinate height. A convention using half that height would change the regulator.
* [Coordinates37](Coordinates37.lean) connects the integral duplication polynomials to Mathlib point addition, including the point at infinity. [Global37](Global37.lean) proves |H(Q) − h_x(Q)| ≤ 2 for every rational point. The argument permits either sign of the common factor of the homogeneous coordinates.
* [Multiples37](Multiples37.lean) checks actual group additions through [64]P. [Primitive37](Primitive37.lean) identifies its naïve height with the earlier sixth duplication certificate and gives 1/20 < H(P) < 3/50. Any nonidentity point of smaller height must have reduced numerator of absolute value below 8 and denominator below 8. [Box37](Box37.lean) exhausts the possibilities by an integer-square test. The six x-coordinates are −1, 0, 1, 2, 6, and 1/4. Each occurs on a checked multiple of P. Therefore P has minimal positive height, is primitive, and the rational torsion is trivial.
* [Generator37](Generator37.lean) proves that **if the rank is one**, every rational point is an integer multiple of P. A linear dependence between Q and P, followed by Euclidean division, would otherwise give a nonzero point with smaller height. This theorem requires no separate saturation assumption.
* [Period37](Period37.lean) uses the three real roots of 4x³−4x+1, in increasing order l,m,h. It proves Ω* = 2π/AGM(√(h−l),√(h−m)) > 4. The equality with the full Néron period still needs a formal proof.
* [Coefficients37](Coefficients37.lean) defines an explicit sequence a(n) using the quadratic-character sum on the cubic, the inputs −2 and −1 at 2 and 37, and the local recurrence. It proves |a(n)| ≤ n² and checks a(1) through a(4) equal 1, −2, −3, 2. Identifying the sequence with the coefficients of the actual Hasse–Weil L-function remains a separate obligation.

## How the numerical interval assumptions were removed

Define c = 2π/√37 and E1(x) = ∫ from x to infinity of exp(−t)/t dt. The candidate D* is the convergent series Σ over n ≥ 1 of 2 a(n) E1(cn)/n.

[Integral37](Integral37.lean) and [Enclose37](Enclose37.lean) bound this actual integral for x > 0. Differentiating −exp(−t)/(t+b) gives comparison integrands. Use b=1 for the lower bound and average b=0 and b=2 for the upper bound.

    exp(−x)/(x+1) ≤ E1(x) ≤ exp(−x) (1/x + 1/(x+2))/2

[Mellin37](Mellin37.lean) proves the first four terms together lie strictly between 0.22 and 0.38. The remaining absolute tail is at most 2(0.36)^5/(1−0.36) < 0.02. Thus [interval37 and quotient](Reduction37.lean) prove

    1/5 < D* < 2/5
    0 < D*/(Ω* H(P)) < 2.

The older 0.30 to 0.31 interval is tighter and still depends on external evidence. The new proof is sufficient for this deduction and uses no external interval file or numerical oracle.

## Remaining assumptions for BSD

The current theorem gives a continuation from weak BSD. If L(1)=0 and L′(1)=D*, its order is one, P generates the rational points, and its leading coefficient is D*. Formal work remains on the central zero, the coefficient identification, and the modular or Mellin argument giving the derivative formula.

For positive b,h and natural a, assume D* b = Ω* H(P) a and v_p(a) ≥ v_p(b)+v_p(h) at every prime, including 2. The arithmetic theorem then proves h = 1 and D* = Ω* H(P). To identify this with the BSD leading coefficient formula one must still relate Ω* to the real period, certify the minimal model and local component factors, identify h with the finite Sha order, and establish rationality and this divisibility. No conclusion about the actual Sha order follows from the interval alone.

## Reproduction

Overlay these files on the previous 37a1 sources after replaying through Orbit37. Run bash replay-discharge37.sh with the pinned built Lean project path as its argument. The logs record individual module builds and leanchecker runs on Nucleus. [AuditDischarge37.log](AuditDischarge37.log) records all 66 theorem dependencies. The extension package contains source and proof evidence only.
