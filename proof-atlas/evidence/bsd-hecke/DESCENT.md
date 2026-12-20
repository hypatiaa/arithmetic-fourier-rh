# Area one and Fermat descent

The RZ1 argument for the curve $y^2=x^3-x$. This mathematical excerpt assumes the chord and tangent group law. [Independent arithmetic replay](replay_rz1.py).

**Lemma A (primitive Pythagorean triples).** Let A, B, C be positive integers with A² + B² = C², gcd(A,B) = 1 and B even. Then there are integers m > n > 0, coprime and of opposite parity, with A = m² − n², B = 2mn and C = m² + n².

*Proof.*
1. Since gcd(A,B) = 1 and B is even, A and C are odd.
2. Then (C+A)/2 and (C−A)/2 are positive integers. Any common divisor of the two divides both their sum C and their difference A; since gcd(A,C) = 1 (a common prime factor of A and C would divide B² and hence B), the two are coprime.
3. Their product is (B/2)². Coprime positive integers whose product is a square are each squares, by unique factorization (Lemma S). So (C+A)/2 = m² and (C−A)/2 = n².
4. Then A = m² − n², C = m² + n² and B = 2mn. Here m > n > 0 because A > 0, gcd(m,n) = 1, and m and n have opposite parity because A is odd. ∎

**Lemma S.** If r, s are coprime positive integers and rs is a square, then r and s are squares. *Proof:* every prime's exponent in rs is even and occurs wholly in r or wholly in s. ∎ **Corollary.** If 2eo = y² with o odd and gcd(e,o) = 1, then o = t² and e = 2s². *Proof:* gcd(2e, o) = 1, so 2e = r² by Lemma S. Then r is even; writing r = 2s gives e = 2s². ∎

**Lemma F (Fermat).** There are no positive integers X, Y, Z with X⁴ − Y⁴ = Z².

*Proof.* Suppose a solution exists, and take one with X minimal.
1. **Reduction to coprime X, Y.** If a prime p divides both X and Y, then p⁴ divides Z², so p² divides Z, and (X/p, Y/p, Z/p²) is a smaller solution. So gcd(X,Y) = 1. Then (Y²)² + Z² = (X²)² with gcd(Y², Z) = 1, since a common prime factor of Y and Z would divide X.
2. **Case Y odd.** First, X is odd. If X were even, then X⁴ ≡ 0 and Y⁴ ≡ 1 (mod 4), so X⁴ − Y⁴ ≡ 3 (mod 4), which is impossible for the square Z². So X and Y are both odd, Z² = X⁴ − Y⁴ is even, and Z is even. Lemma A, with A = Y² and B = Z, gives Y² = m² − n², Z = 2mn and X² = m² + n². Hence m⁴ − n⁴ = (m² − n²)(m² + n²) = (XY)².
   - m > 0, n > 0 (since Z > 0) and XY > 0;
   - m < X, because X² = m² + n² > m².

   This contradicts the minimality of X.
3. **Case Y even.** Then Z is odd. Lemma A, with A = Z and B = Y², gives Z = m² − n², Y² = 2mn and X² = m² + n², with m, n coprime and of opposite parity.
   - Let e be the even one of m, n and o the odd one. The Corollary gives o = t² and e = 2s², with s, t > 0.
   - Then X² = e² + o² = (2s²)² + (t²)², a primitive triple with even member 2s², because gcd(e,o) = 1.
   - Lemma A gives t² = p² − q², 2s² = 2pq and X = p² + q², with p > q > 0 coprime.
   - From pq = s² and Lemma S, p = a² and q = b². Hence a⁴ − b⁴ = t², with a, b, t > 0.
   - Finally a ≤ a² = p < p² + q² = X.

   This contradicts the minimality of X. ∎

**Theorem (RZ1 has algebraic rank 0).** E(ℚ) has no point of infinite order. Hence E(ℚ) = E(ℚ)_tors, and its rank (the dimension of E(ℚ) ⊗ ℚ) is 0. This needs no Mordell–Weil theorem.

*Proof.* Suppose P = (x, y) ∈ E(ℚ) has infinite order.
1. P is not 2-torsion, so y ≠ 0.
2. The tangent at P has slope λ = (3x² − 1)/(2y). The x-coordinate of 2P is X = λ² − 2x, by Vieta on the cubic cut out by the tangent. On the curve, X = (x² + 1)²/(4y²).
3. Also X − 1 = ((x² − 2x − 1)/(2y))² and X + 1 = ((x² + 2x − 1)/(2y))².
4. Steps 2 and 3 are polynomial identities modulo y² = x³ − x.
5. So X = u², X − 1 = v² and X + 1 = w² with u, v, w ∈ ℚ.
   - u ≠ 0, since x² + 1 > 0.
   - w ≠ 0, since X + 1 ≥ 1.
   - v ≠ 0: otherwise X = 1, so 2P = (1, 0), which is 2-torsion. Then 4P = O and P is torsion, a contradiction.
6. Then (vw)² = u⁴ − 1. Write u = a/c in lowest terms with c > 0. Then (c²vw)² = a⁴ − c⁴. Here z := c²vw is rational with z² an integer, so z is an integer, and z ≠ 0.
7. Thus |a|⁴ − c⁴ = z² with |a|, c, |z| positive integers. This contradicts Lemma F. ∎
