# Paying a negative Möbius band from its proper divisors

For a right-band integer \(n>1\), \(\mu(n)=-\sum_{a\mid n,\ a<n}\mu(a)\). All proper divisors of \(75m<n\le76m\) lie below or at \(38m\). If \(v\) is the Möbius sum on the right band and \(c_a\) counts its multiples of \(a\), then \(\sum_{a\le38m}\mu(a)c_a=-v\). Thus the negative term \(-3v^2/2\) has an exact payment: reserve \(3c_ac_b/2\) from the kernel at each ordered inner pair \((a,b)\), retaining its sign \(\mu(a)\mu(b)\). The total payment is \(3v^2/2\).

For every \(m\ge1\) and \(10000m^2\le t\le11000m^2\), at most \(90/527\) of any inner kernel coefficient is reserved. The two bands plus the payment give \(5(u+v)^2/2\), where \(u\) is the left-band Möbius sum. At \(m=9\), for example, the actual band contributes \(-6\) and the inner pairs contribute \(+6\). This is a uniform estimate for the **combined** contribution. The isolated value of \(v^2\) can be large. [Signed transfer](BandPayment.lean#L43) · [Exact cancellation](BandPayment.lean#L119) · [Capacity theorem](Capacity.lean#L30)

## Entire upper-half block at every cutoff

Let \(B=\lfloor\sqrt t\rfloor\ge2\), \(D=\lfloor B/2\rfloor+1\), \(U=[D,B]\), \(L=\{n\in U:3Dn\le t\}\), and \(V_E=\sum_{n\in E}\mu(n)\). For outer indices \(n,m\), only quotients 1, 2, and 3 occur in \(K(\lfloor t/(nm)\rfloor)\), where \(K(q)=\sum_{k\le q}\lfloor q/k\rfloor/k\). Add the coefficient
\[
 e(n,m)=\frac52+\frac43\,{\bf1}_{n,m\in L}-K(\lfloor t/(nm)\rfloor).
\]
It lies in \([0,3/2]\). For inner \(a,b<D\) the charge is \(E_{ab}=\sum_{n,m\in U,\ a\mid n,\ b\mid m}e(n,m)\). This definition counts all collisions at the same ordered pair. Lean proves
\[
 0\le E_{ab}\le \frac35 K(\lfloor t/(ab)\rfloor).
\]
The double divisor identity gives an exact completion
\[
 Q_{UU}(t)+\sum_{a,b<D,\ a,b\ge1}\mu(a)\mu(b) E_{ab}
       =\frac52 V_U^2+\frac43 V_L^2 .
\]
This allocation is an alternative to the narrow-band allocation above. The two use some of the same coefficients. Signs of individual booked terms are preserved, and the right-hand side proves nonnegativity of the joint contribution. [Double transfer](OuterPayment.lean#L154) · [Uniform capacity](Capacity.lean#L45) · [Completed squares](OuterPayment.lean#L176)

## Where the full signed estimate now stands

The remaining kernel acts on \(1\le a,b<D\). It is
\[
 K_{\rm rem}(a,b)=K(\lfloor t/(ab)\rfloor)-E_{ab}
 -\sum_{n\in U,\ b\mid n}K(\lfloor t/(an)\rfloor)
 -\sum_{n\in U,\ a\mid n}K(\lfloor t/(nb)\rfloor).
\]
The last two sums carry the two mixed orientations through the same proper-divisor identity. Thus, exactly,
\[
 R(t)=-\frac52 V_U^2-\frac43 V_L^2-\Delta(t)
      -\sum_{a,b<D,\ a,b\ge1}\mu(a)\mu(b)K_{\rm rem}(a,b).
\]
A lower bound \(-CB\) for the last signed sum suffices for the sought endpoint upper bound on \(R\). The exact equation also permits using the displayed positive squares and diagonal to offset a larger negative residual. The new inner kernel differs from the original floor kernel, so repeating the upper-half completion would require a new bound on its coefficients. On the smaller shell the residual mean is at most \(-545-3117845/10194<-850\); hence a simple nonnegativity claim for it already fails with the true Möbius signs. [Full Lean identity](Capacity.lean#L63) · [Exact inner kernel](OuterPayment.lean#L250) · [Previous shell-mean certificate](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/79122516f0a066c0d55196600ce1d54f234e9e44/proof-atlas/evidence/hard-pair-bridge/SHELL_WINDOWS.json)

## Checks

Sage checked the two original windows and their three full square shells (1,992,773 distinct cutoffs). The raw upper-half form was strictly negative at every tested cutoff. Its completed value was nonnegative throughout, as the all-cutoff theorem predicts. The numerical note includes the exact ranges and an alternative constant completion evaluated in Sage. [Derivations and worked examples](SAGE_BANDS.md) · [Upper-half tests](OUTER_HALF.json) · [Narrow-band tests](BAND_CERTIFICATE.json)

The 15 public Lean theorems compiled with warnings as errors on Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, and passed independent leanchecker replay. With the prerequisite **QuadraticBridge** and its imports available, compile **BandPayment**, **OuterPayment**, **Capacity**, then **PaymentAudit**. To reproduce the numerical data run **sage -python band_certificate.py** and **sage -python outer_half.py** in this folder. [Prerequisite](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/79122516f0a066c0d55196600ce1d54f234e9e44/proof-atlas/evidence/hard-pair-bridge) · [Kernel replay and axiom lists](LEAN_REPLAY.txt)
