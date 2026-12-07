# García larger-ratio balance

The principal automorphic window gives the uniform bound asked for at
`gTail`. The argument below gives a stronger estimate that controls the
absolute signed total of each common-divisor layer, uniformly in the
reduced-height threshold. It uses the published Lean theorem
`mertens_cancellation_from_principal_window`. The exact unlayered
identity and its transfer from a supplied band estimate are checked in
Lean. The stronger layer calculation and its bound are written proofs
with exact finite checks.
[Pinned Mertens theorem and dependency audit](https://github.com/hypatiaa/FVLT/blob/deb26a3905cb970c061850d12080239f3b73f903/Lean/projects/square-root-cancellation/principal-window/PrincipalBand.lean#L10-L18)

## The exact target

Let \(V(X)\) be the sum of \(\mu(q)\) over \(X/2<q\le X\) with
\((q,6)=1\). Let \(Q(X)\) be its diagonal squarefree count. Write
\(L_Y(X)\) and \(H_Y(X)\) for the off-diagonal sums with
\(\max(q,r)/(q,r)\le Y\) and \(\max(q,r)/(q,r)>Y\), respectively. Each
sum counts both orders. Write \(C(Y)\) for the García low-pair density
coefficient. Then

\[
V(X)^2=Q(X)+L_Y(X)+H_Y(X).
\]

The existing Lean theorem at \(Y=\lfloor X^{1/3}\rfloor\) gives
\(|L_Y-XC(Y)|\ll_\varepsilon X^{1+\varepsilon}\).
Consequently the precise atlas quantity satisfies

\[
H_Y(X)+XC(Y)=V(X)^2-Q(X)+(XC(Y)-L_Y(X)).
\]

Since \(0\le Q\le X\), a one-sided upper bound of order
\(X^{1+\varepsilon}\) for every \(\varepsilon>0\) is equivalent to
\(|V(X)|\ll_\varepsilon X^{1/2+\varepsilon}\). The principal-window band
theorem settles the atlas bound immediately, even in absolute value.
The following calculation also bounds how much imbalance the separate
common-divisor layers can carry.
[Existing García count](https://github.com/hypatiaa/FVLT/blob/adfb00586e67cda9dc54fec7f189a7b80c6f0b37/Lean/projects/garcia-pair-count/DenominatorPairs.lean#L135-L151)

## Lean transfer

`denominatorBand_eq_floor` identifies the natural-cutoff window
with the floor conventions used in the crystal-slab definition.
`cube_root_balance_identity` checks the exact diagonal, low-pair and
high-pair partition for every natural threshold. The last theorem,
`cube_root_balance_of_band`, combines the partition, the diagonal
bound and the published cube-root counting error. A band estimate
with exponent \(1/2+\varepsilon/2\) gives a two-sided bound for
\(H_Y+XC(Y)\) with exponent \(1+\varepsilon\).

The new transfer imports the García counting development on Lean
4.35.0. Its analytic premise is supplied mathematically by the
separately replayed principal-window band result on Lean 4.33.1.
The two packages were checked on their respective toolchains. Their
composition here is a written application of the verified transfer.
[Lean transfer](https://github.com/hypatiaa/FVLT/blob/d3f7686dbfa05501da2c56ca9001f87791157077/Lean/projects/garcia-pair-count/GarciaBalance.lean#L165) · [Standalone axiom audit](https://github.com/hypatiaa/FVLT/blob/d3f7686dbfa05501da2c56ca9001f87791157077/Lean/projects/garcia-pair-count/AxiomAuditGarciaBalance.lean) · [Scout replay receipt](https://github.com/hypatiaa/FVLT/blob/d3f7686dbfa05501da2c56ca9001f87791157077/Lean/projects/garcia-pair-count/SCOUT_REPLAY.log)

## Expose the larger-height layers

For a fixed common divisor \(d\), write \(q=da\), \(r=db\). A nonzero term
requires squarefree \(d\) coprime to six, with \(a,b\) coprime to \(6d\).
Its sign is \(\mu(a)\mu(b)\). Expand
\(1_{(a,b)=1}=\sum_{\ell\mid(a,b)}\mu(\ell)\) and set \(k=d\ell\).
For \(z\ge0\), define

\[
F_k(z)=
\sum_{\substack{X/(2k)<m\le\min(X/k,z)\\(m,6k)=1}}\mu(m).
\]

For \(Y\ge1\) and squarefree \(d\) coprime to six, the resulting signed
layer is exactly

\[
H_{Y,d}(X)=
\sum_{\substack{\ell\le X/d,\ (\ell,6d)=1}}
\mu(\ell)\bigl[F_{d\ell}(X/(d\ell))^2-F_{d\ell}(Y/\ell)^2\bigr].
\]

All other layers vanish. The first square includes all pairs in the
window. The second removes the pairs with both reduced denominators at
most \(Y\). The divisor sum enforces \((a,b)=1\), so the only possible
diagonal in reduced coordinates has \(a=b=1\), which has height at most
\(Y\). For squarefree \(\ell\), writing \(a=\ell m\) and \(b=\ell n\)
changes the two signs by the same factor, with square \(1\). Terms with
\(\mu(\ell)=0\) contribute zero.

## Bound the layers using the principal window

For \(K\ge1\), define \(M_K(t)=\sum_{n\le t,\,(n,K)=1}\mu(n)\).
Exact divisor convolution gives

\[
M_K(t)=\sum_{\substack{h\le t\\p\mid h\ \Rightarrow\ p\mid K}}M(t/h).
\]

At a prime dividing \(K\), the geometric series for the allowed powers
of \(h\) cancels the local factor \(1-p^{-s}\) of the Möbius
coefficients. Equivalently, the coefficient of any integer divisible
by such a prime vanishes because the two possible nonzero Möbius terms
at that prime are \(1,-1\).

Fix \(\varepsilon>0\), put \(s=1/2+\varepsilon/2\), and apply the
principal-window theorem to the ordinary prefix \(M\). This yields

\[
|M_K(t)|\ll_\varepsilon t^{s}\prod_{p\mid K}(1-p^{-s})^{-1}
\ll_\varepsilon t^{s}K^{\varepsilon/4}.
\]

For the final inequality compare each large-prime factor with
\(p^{\varepsilon/4}\) and absorb the finitely many smaller primes into a
constant. Thus each \(F_k\), a difference of two such prefixes, satisfies
\(|F_k(z)|\ll_\varepsilon (X/k)^s k^{\varepsilon/4}\) uniformly in \(z\).
Since the squares are nonnegative, the absolute difference of the two
squares is bounded by the larger square. This gives the stronger result

\[
\boxed{\displaystyle
\sum_d |H_{Y,d}(X)|
\ll_\varepsilon X^{1+\varepsilon}
  \sum_{d,\ell\ge1}(d\ell)^{-1-\varepsilon/2}
=X^{1+\varepsilon}\, O_\varepsilon(1)
\quad(Y\ge1).}
\]

The double series equals \(\zeta(1+\varepsilon/2)^2\). This argument uses
no RH or GRH hypothesis. Its analytic input is Alpöge’s principal
window as compiled in the pinned Mertens theorem.

## Where a proof from the Möbius signs alone stalls

At the cube-root threshold and \(X\ge2\), \(Y\le X/2\). The particular
term \(d=\ell=1\) has zero truncated sum and full square \(V(X)^2\).
Therefore applying the triangle inequality to these squared-prefix cells
before supplying the analytic input leaves the original square-root
problem in a single cell. An independent proof through the original
García balance still needs an estimate on the signed combination
\(H_Y+XC(Y)\) from arithmetic alone. The principal-window proof
supplies the bound through a separate verified analytic route.

## Exact checks

[The Python checker](check.py) compared every nonzero common-divisor
layer against direct pair enumeration in 1,377 small \((X,Y)\) cases.
An independent Nucleus Sage 10.9 calculation using Sage's Möbius
function and divisor enumeration passed 30 further cases. The large
rows in [the output](check-output.csv) use the inversion formula.
At \(X=10^6\), the low contribution is \(224664\), the high contribution
is \(-369248\), and \(151980+224664-369248=86^2\). The sum of absolute
high-layer totals at the same cutoff is \(835276\).

At \(X=10^7\), the cube-root height is \(215\) and the corresponding
identity is \(1519840+2816088-3834664=708^2\). The absolute high-layer
total is \(8300760\). These finite rows test the decomposition. The
uniform rate follows from the principal-window input and the convergent
double series.
