# Exact payments on the two-band block and the full upper half

## Two bands

Let \(10000m^2\le t\le11000m^2\), and let \(u,v\) be the Möbius sums on \((62m,63m]\) and \((75m,76m]\). Their combined form is \(5(u+v)^2/2-3v^2/2\). Set \(c_a=\lfloor76m/a\rfloor-\lfloor75m/a\rfloor\) for \(a\le38m\). Every proper divisor of a right-band integer is in that inner interval. The divisor identity \(\sum_{a\mid n}\mu(a)=0\) for \(n>1\) gives \(\sum_{a\le38m}\mu(a)c_a=-v\). Booking \(3c_ac_b/2\) at each ordered inner pair contributes exactly \(3v^2/2\). Both positive and negative summands of the booking are included.

| Shell \(B=\lfloor\sqrt t\rfloor\) | \(m\) | \((u,v)\) | Original | Payment | Completed | Maximum fraction of a kernel entry booked |
|---|---:|---:|---:|---:|---:|---:|
| 2,548 | 25 | (−1,−1) | 17/2 | 3/2 | 10 | 630/4169 |
| 496,918 | 4,969 | (−49,−24) | 24917/2 | 864 | 26645/2 | 90/527 |
| 496,919 | 4,969 | (−49,−24) | 24917/2 | 864 | 26645/2 | 90/527 |

In each shell the displayed maximum is attained even when restricted to pairs with nonzero Möbius signs. At the smaller shell the total incidence masses with signs \(+1,-1\) are 70 and 69; in each large shell they are 21,344 and 21,320. Thus the squares in the table reflect a signed sum with substantial internal cancellation.

Across the first 200 scales, 69 have a genuinely negative two-band form for the actual Möbius weights. The first three, together with their payments, are

| \(m\) | \((u,v)\) | Original | Payment | Completed |
|---:|---:|---:|---:|---:|
| 6 | (−1,2) | −7/2 | 6 | 5/2 |
| 9 | (2,−2) | −6 | 6 | 0 |
| 11 | (2,−3) | −11 | 27/2 | 5/2 |

To verify the capacity, write \(K(x)=\sum_{d\le x}\lfloor x/d\rfloor/d\). If \(c_a\ge2\), successive multiples are \(a\) apart, giving \(a\le m\) and \(ac_a\le m+a\le2m\). When \(c_a=1\), \(ac_a\le38m\). Thus \(\lfloor t/(ab)\rfloor\ge6c_ac_b\) for all pairs. Superadditivity of \(K\) gives \(K(\lfloor t/(ab)\rfloor)\ge(527/60)c_ac_b\). For the exact maxima in the table, whenever either incidence count is at least two the floor is at least \(131c_ac_b\). Among pairs with both counts one, the largest single-incidence endpoint attains the minimum kernel. The inner and outer supports are disjoint. [Sage program](band_certificate.py) · [Exact two-band certificates](BAND_CERTIFICATE.json)

## Entire upper half

Set \(B=\lfloor\sqrt t\rfloor\ge2\), \(D=\lfloor B/2\rfloor+1\), \(U=[D,B]\), \(L=\{n\in U:3Dn\le t\}\), and \(V_E=\sum_{n\in E}\mu(n)\). For \(n,m\in U\), the kernel takes the exact form
\[
 k(n,m)=1+\tfrac32[2nm\le t]+\tfrac43[3nm\le t].
\]
When \(3nm\le t\), both coordinates lie in \(L\); throughout \(L^2\), \(2nm\le t\) since \(t<4D^2\). Consequently
\[
 e(n,m)=\tfrac52+\tfrac43[n,m\in L]-k(n,m)\quad\hbox{satisfies}\quad 0\le e(n,m)\le\tfrac32.
\]
Charge an ordered inner pair \((a,b)\) the sum of \(e(n,m)\) over \(a\mid n,\ b\mid m,\ n,m\in U\). The number of available multiples is \(C_a=\lceil\lfloor B/a\rfloor/2\rceil\), and \(aC_a\le 2B/3\) for \(1\le a<D\). Thus \(\lfloor t/(ab)\rfloor\ge2C_aC_b\). Since \(K(2)=5/2\), superadditivity pays the full charge at every entry. Reindexing the signed inner sum and using the proper-divisor identity twice now leaves exactly
\[
 \sum_{n,m\in U}\mu(n)\mu(m)k(n,m)+
 \sum_{a,b<D}\mu(a)\mu(b)\sum_{\substack{n,m\in U\\a\mid n,\ b\mid m}}e(n,m)
 =\tfrac52 V_U^2+\tfrac43 V_L^2.
\]
All sums include the diagonal and both ordered orientations. This payment and the earlier two-band booking are alternative allocations. Adding them without accounting for their common entries would spend some capacity twice.

| Whole shell \(B\) | Cutoffs | Raw outer form, exact range | Completed nested form, exact range |
|---:|---:|---:|---:|
| 2,548 | 5,097 | [−5981/6, −2549/3] | [1727/6, 1943/6] |
| 496,918 | 993,837 | [−16705/3, −4283] | [48520/3, 16468] |
| 496,919 | 993,839 | [−15673/3, −12013/3] | [32901/2, 100487/6] |

The raw Möbius outer form is strictly negative at every cutoff tested. The Sage replay dynamically counts ordered pairs crossing \(2nm=t\) or \(3nm=t\) across each shell, checking each final value against a fresh quotient count. A second computation weights the outer indices by the actual sieved sums of their proper-divisor signs and evaluates the signed booked amounts. Exact reindexed payment and raw form sum to the completed value at every cutoff. Both original windows are also reported separately. A direct entry-by-entry check of both charge kernels covers every cutoff for \(2\le B\le15\). [Sage replay](outer_half.py) · [Exact extrema, locations, means, and original windows](OUTER_HALF.json)

## Alternative constant target

The same incidence transfer also permits the constant kernel \(K(3)=23/6\), so the completed form is \(23 V_U^2/6\). Here \(0\le 23/6-k(n,m)\le 17/6\). To prove capacity in this version, set \(N=C_a C_b\). For \(N\ge3\) one has \(K(2N)\ge17N/6\) by superadditivity in steps of three. Check the three initial cases \(N=3,4,5\) using \(K(6),K(8),K(10)\). For \(N=1,2\) use the bounds \(\lfloor t/(ab)\rfloor\ge4,6\), respectively: both \(\lfloor B/a\rfloor,\lfloor B/b\rfloor\) are at least two, and a count \(C_a=2\) requires \(\lfloor B/a\rfloor\ge3\). This suffices for the same entrywise charge. More generally it pays **any nonnegative outer matrix bounded by \(17/6\)** under this transfer, if that whole matrix is booked once. The constant completion has exact values \(575/6,184/3,69/2\) in the three shells. This capacity strengthening is a written argument, independently tested in Sage.

The unbooked signed complement still requires analysis. In the smaller shell the previously certified mean of full \(Q\) is at most \(-545\), and the exact observed nested completed mean is \(3117845/10194\). The complementary mean is therefore at most \(-545-3117845/10194<-850\). For the constant completion the same calculation gives an upper bound of \(-545-575/6<-640\). Thus the rest can have negative sign even with the actual Möbius weights. Neither calculation excludes the desired linear-in-\(B\) lower bound. [Full-form shell enclosure](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/79122516f0a066c0d55196600ce1d54f234e9e44/proof-atlas/evidence/hard-pair-bridge/SHELL_WINDOWS.json)

Run **sage -python band_certificate.py** and **sage -python outer_half.py** with both scripts in the same directory. The JSON outputs use exact integers and rational strings.
