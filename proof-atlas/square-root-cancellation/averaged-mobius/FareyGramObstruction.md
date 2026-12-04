# A retained Farey direction that the floor identity cannot control

The large-denominator tail in the retained-cluster calculation asks for \(O_\varepsilon(N^{2+\varepsilon})\) on the squared rank error with weight \(1/q\) at each reduced anchor. The exact arithmetic transform uses centered columns \(U_j(x)=\sum_{k\le j}(\{kx\}-b_q)\) at \(x=a/q\), where \(b_q=(q-1)/(2q)\) and \(j=\lfloor N/d\rfloor\). The coefficient vector of interest is the Möbius function. [Retained tail in the atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#clusters)

Write \(I_j=\{d:\lfloor N/d\rfloor=j\}\) and let \(s_j\) be its squarefree count. The squarefree counting formula gives \(s_1\sim 3N/\pi^2\) and \(s_2\sim N/\pi^2\); it follows by summing the squarefree indicator \(\sum_{k^2\mid d}\mu(k)\) with an \(O(\sqrt N)\) error. For all sufficiently large \(N\), choose exactly \(2s_2+1\) squarefree indices in \(I_1\) with coefficient \(+1\), all squarefree indices in \(I_2\) with coefficient \(-1\), and zero elsewhere. This manufactured coefficient vector is supported on squarefree indices and satisfies the exact floor-weighted identity with right side one.

Its centered output is 
\[
s_2(2U_1(x)-U_2(x))+U_1(x)=s_2(x-\{2x\})+U_1(x).
\]
On \(x\in[1/4,3/4]\), one has \,\(|x-\{2x\}|\ge 1/4\), and the \(U_1\) term is bounded. The value at \(x=1/2\) also satisfies this inequality. At a fixed denominator \(q\), inclusion–exclusion counts \(\varphi(q)/2+O(\tau(q))\) reduced numerators in that interval. The total \(1/q\) weight over \(N/8<q\le N/4\) is \(\asymp N\): the main term follows from \(\sum_{q\le y}\varphi(q)=3y^2/\pi^2+O(y\log(2y))\), and the weighted error is \(O(\log N)\). The squared output on this band is therefore \(\gg N^3\).

This rules out a uniform bound of the required size for the class of all bounded squarefree-supported coefficient vectors with the floor identity. The actual Möbius coefficients obey substantially more constraints. In particular the two low-quotient directions in this example are controlled by their actual arithmetic block sums, such as \(M(N)-M(N/2)\) and \(M(N/2)-M(N/3)\). A Farey Gram estimate has to use such information or explicitly project the low-quotient directions out and bound their contributions separately.
