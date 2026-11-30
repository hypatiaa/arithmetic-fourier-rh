# A constant-one bound for sampling the original Farey ranks

For order $N\ge2$, let $0<r_1<\cdots<r_m=1$ be the positive Farey fractions. Write $A(t)=\#\{i:r_i\le t\}$, $D(t)=A(t)-mt$, and use the Franel energy from the atlas,

$$I_N=m\sum_i(r_i-i/m)^2+1/12.$$

For **any subset** $P$ of interior reduced fractions of order $N$,

$$\boxed{\displaystyle\sum_{a/q\in P}\frac{D(a/q)^2}{q}\ \le\ N I_N.}$$

In particular, $P$ can be the actual parents with $Q<q\le\lfloor N/4\rfloor$. All ranks are taken at order $N$. This is a written proof with an exact finite check.

## Two sides of one jump

Around $x=a/q$, take the interval of radius $h_x=1/(2qN)$. It lies inside $[0,1]$. Distinct fractions $a/q,b/r$ are at least $1/(qr)$ apart and $h_x+h_y\le1/(qr)$ since $q+r\le2N$. Thus the intervals have disjoint interiors. The only rank jump in the interior of each interval is the anchor itself.

Put $F(t)=D(t)+1/2$. At equal distances $0<u<h_x$, the original rank to the right is $A(x)$ and to the left it is $A(x)-1$. Hence

$$F(x+u)=D(x)+(1/2-mu),\qquad F(x-u)=D(x)-(1/2-mu).$$

The cross terms cancel *at each distance*. Integration gives the exact local payment

$$\int_{x-h_x}^{x+h_x} F(t)^2\,dt
=\frac{D(x)^2}{qN}+2\int_0^{h_x}(1/2-mu)^2\,du.$$

For the global normalization, $\int A^2=\sum_i(2i-1)(1-r_i)$ and $\int tA=\tfrac12\sum_i(1-r_i^2)$ by expanding interval indicators. Also $\sum_i r_i=(m+1)/2$ by reflection of the interior fractions and inclusion of $1$. Substitution gives $\int D=-1/2$ and $\int D^2=m\sum_i(r_i-i/m)^2+1/3$. Therefore $\int F^2=I_N$. Sum the local identity and use disjointness to obtain the boxed inequality. The slack consists exactly of the nonnegative local integrals above and the energy on the uncovered intervals, after multiplying by $N$.

## Where this closes the route

The replayed composition `franel_growth_holds` supplies $I_N\ll_\varepsilon N^{1+\varepsilon}$ from the imported `rhOfAll`. The sampling inequality then gives the required $O_\varepsilon(N^{2+\varepsilon})$ for the entire offset sum, including the large denominators. The FVLT independent route still needs a uniform estimate. The local pairing cancels the rank jump but leaves the square of the **common offset** $D(x)$. A bound for $I_N$ on this scale is already equivalent to RH. Feeding it into this inequality gives the external direction only.

The companion script checks all original ranks, both sides of every interior jump, the exact local payment, the global integral normalization, and the aggregate bound at each $2\le N\le64$.
