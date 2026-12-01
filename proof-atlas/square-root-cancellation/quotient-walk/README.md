# The common interior and the quotient walk in Lean

On the square shell \(B^2\le X<(B+1)^2\), put \(H=B^2\) and \(L=\lfloor((B+1)^2-1)/2\rfloor\). The common interior carries the actual Möbius weights \(c(n)=1_{(n,6)=1}\mu(n)\). Every denominator \(L<n\le H\) occurs at every cutoff on this shell.

* [QuotientInterior](QuotientInterior.lean) derives the signed divisor-pair identity from Dirichlet convolution. For \(B\ge3\), the sum of \(c(n)\) on the interior equals the negative ordered sum of \(c(a)c(b)[C(\lfloor H/(ab)\rfloor)-C(\lfloor L/(ab)\rfloor)]\) over \(1\le a,b\le B\). Here \(C(x)\) counts positive integers through \(x\) coprime to six.
* [QuotientCells](QuotientCells.lean) identifies \(C(n)\) with \(\lfloor(n+5)/6\rfloor+\lfloor(n+1)/6\rfloor\). When \(B\ge100\), a class meeting \(B<t\le6B/5\) contains at most one odd product. Its kernel is at least \(B/10\).
* [QuotientFamilies](QuotientFamilies.lean) enumerates the two ordered pairs of \(5p\) and the six of \(35p\), for primes \(p>7\) in the product window. [QuotientVariation](QuotientVariation.lean) groups the eligible products by both endpoint quotients. A \(5p\) class steps downward by twice its kernel, and a \(35p\) class steps upward by six times its kernel.
* [QuotientPrimeSupply](QuotientPrimeSupply.lean) derives the prime counts for both families from the Chebyshev prime number theorem. [QuotientPNT](QuotientPNT.lean) supplies that theorem from the existing arithmetic–Fourier library. [QuotientUnconditional](QuotientUnconditional.lean) composes these counts with the finite estimates. For every sufficiently large \(B\), downward movement is at least \(B^2/(1000\log B)\) and upward movement is at least \(B^2/(3000\log B)\). Each movement sums a single sign of the actual grouped increments.
* [QuotientStrip](QuotientStrip.lean) bounds the lower-endpoint replacement for any selection of positive ordered pairs, including a product prefix. [QuotientHalf](QuotientHalf.lean) applies it to the actual common interior. Writing \(u=\lfloor B^2/(ab)\rfloor\), its one-quotient walk uses \(C(u)-C(\lfloor u/2\rfloor)\). For every \(\epsilon>0\), its error is at most \(K_\epsilon B^{1+2\epsilon}\) on every shell.
* The [fixed-window theorem](QuotientWindowLimit.lean) uses partial summation and the Chebyshev prime number theorem to obtain \(\sum_{B/d<p\le6B/(5d)}\log(p)/p\longrightarrow\log(6/5)\) for every fixed integer \(d\ge2\), with \(p>7\). [Removing the log weight](QuotientLogWeight.lean) gives the same limit for \(\log(B)\sum1/p\). [The repayment theorem](QuotientRepaymentLimit.lean) applies these limits to actual quotient-class payments. The ratio of the upward payment on the \(35p\) family to the downward payment on the \(5p\) family tends to \(3/7\).

The remaining estimate concerns the **signed** one-quotient walk. Large variation of both signs explains why taking their absolute sizes loses the required scale.

### The open signed estimate

Write W(B) for the signed one-quotient sum over all eligible ordered pairs. The shell-endpoint replacement is already controlled at Oε(B^(1+2ε)). To finish this step of the independent band argument requires |W(B)| ≪ε B^(1+2ε) for every ε > 0. The 3/7 ratio compares the 35p and 5p families in the fixed product window only. The full signed walk contains other quotient classes.

### Reproduction

The three receipts cover the [signed interior and half-endpoint error](QUOTIENT_HALF_REPLAY.txt), the [two unconditional variation bounds](QUOTIENT_JOINT_REPLAY.txt), and the [unconditional repayment ratio](QUOTIENT_REPAYMENT_REPLAY.txt). The release uses Lean 4.35.0 and Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679. The joint checks import the previously kernel-replayed arithmetic–Fourier library. The compiled import in the recorded checks has SHA-256 34bc69a105f1084ee8b6c77119632bae8c17f22669b36c84dcd5743172fff649.

The [pinned Verified.lean](../../../Verified.lean) and its [upstream kernel receipt](../../../verification/strict436_Verified.log) have the same source and receipt digests as the imported theorem recorded in the joint replay. [DivisorPower.lean](DivisorPower.lean) comes byte for byte from the signed fourth-moment package. Its digest is in the half-endpoint receipt. The joint receipt keeps the original results and digests and redacts local paths and the host name. The half-endpoint and repayment receipts are byte-for-byte originals. [Package SHA-256 hashes](SHA256SUMS.txt)

From the repository root, use `lake exe cache get` and `lake build ArithmeticFourierRH` to build the pinned import. Then run the following from this evidence directory. The replay compiles the named modules, checks their axioms, and replays those modules against their imports. A fresh platform build can produce a different imported object digest. The script accepts MATHLIB_PACKAGES, LEAN_BINDIR, and VERIFIED_BUILD overrides for a prepared dependency installation.

~~~text
python replay.py QuotientInterior DivisorPower QuotientStrip QuotientHalf
python replay.py QuotientCells QuotientFamilies QuotientVariation QuotientPrimeSupply QuotientGrowth QuotientPNT QuotientUnconditional
python replay.py QuotientCells QuotientFamilies QuotientVariation QuotientPrimeSupply QuotientWindowLimit QuotientRepayment QuotientLogWeight QuotientRepaymentLimit
~~~
