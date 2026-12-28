# A full noise law for positive value recovery

This supplements [Theorem 124](../paper/Samples108.tex). Natural logarithms are used throughout. The results concern uniform worst-case coefficient recovery, not the actual growth of a prescribed series.

## Arbitrary positive Gevrey order

In Section 500 replace \(m!\) by \((m!)^s\), where \(s>0\) is fixed. Allow either the real class or its holomorphic sector subclass, with the same \(C,D,\epsilon_0>0\). Let \(E_n(\delta)\) be the smallest worst-case absolute error possible for \(B_n\) from the whole positive interval at tolerance \(\delta>0\). At order \(n\) the adversary may choose the function and add any error bounded in absolute value by \(\delta\) at every positive point. Put
\[
 \eta=\min(\delta/C,1),\qquad L=\log(1/\eta).
\]
For every sufficiently large \(n\), uniformly in \(\delta\),
\[
 \boxed{\quad
 (E_n(\delta)/C)^{1/n}\asymp_s
      D\,\eta^{1/n}\frac{(n+L)^{s+2}}{n^2}.\quad}                    \tag{1}
\]
The threshold for sufficiently large \(n\) may also depend on \(D\epsilon_0\). The upper bound uses \(O(n+L)\) nonadaptive positive samples. In particular for tolerance \(\delta_n\) and uniform root error tending to zero, the necessary and sufficient condition is
\[
 \frac{\log(1/\delta_n)}n-s\log n-(s+2)\log\log n\longrightarrow+\infty .
                                                                    \tag{2}
\]
When (2) holds, \(O(n\log n)\) samples always suffice.

Normalize \(x=D\epsilon\) and divide function values by \(C\), so \(C=D=1\) and the output scales by \(CD^n\). The normalized coefficients satisfy \(|B_j|\le(j!)^s\) by the successive remainder estimates at zero. If \(\delta/C\ge1\), return zero for the upper bound. The lower bound can always use the smaller tolerance \(\eta\).

**Upper bound.** Let \(m=\lceil n+L\rceil\), \(r=e^{-1}(m+1)^{-s}\). Interpolate at the Lobatto points \(x=r v_i\), where \(v_i=(1-\cos(i\pi/m))/2\), \(0\le i\le m\). Use the known zero at the origin, so only \(m\) positive samples are required. At these points the aggregate error from the degree-\(m\) asymptotic polynomial and the measurements is bounded by \(\eta+e^{-m-1}\le2\eta\).

For each Lagrange polynomial \(\ell_i\), the sign of \([v^n]\ell_i\) is \((-1)^{i+n}\) when nonzero. Indeed the numerator has nonnegative roots and the denominator has sign \((-1)^{m-i}\). Thus the full coefficient functional on arbitrary bounded nodal vectors has exact norm
\[
 \sum_{i=0}^m |[v^n]\ell_i|=|[v^n]T_m(1-2v)|
      \le (e m/n)^{2n}.                                           \tag{3}
\]
The equality uses \(T_m(1-2v_i)=(-1)^i\). Prescribing zero at node zero only decreases the norm. Multiplying by \(2\eta r^{-n}\) gives the upper bound. Eliminating an extraneous factor \(m\) matters when the tolerance is extremely small.

**Lower bound.** Put \(K=\log11+s 2^{1/s}\), \(m=2n+\lceil L/K\rceil\), \(b=m^s\), \(\Delta=\eta e^{-K(2n+1)}\). Take
\[
  f(x)=\frac{\Delta}2\left(T_m\left(\frac{1-bx}{1+bx}\right)-1\right).
\]
Both signs agree with zero data at the stated tolerance. As in Section 502, the disk radius \(1/(2b)\) gives order-\(j\) remainder at most \(\Delta 11^m (2b)^j|x|^j\) along the right half-plane. Since
\[
 (2b)^j/(j!)^s\le\exp(s(2b)^{1/s}),\qquad \Delta e^{Km}\le1,
\]
the entire remainder class is satisfied for the same constants. The sign alignment in Section 502 gives
\[
 |B_n(f)|\ge\frac{\Delta}2
             \left(\frac{3b m^2}{4n^2}\right)^n .
\]
This proves (1) because \(m\asymp_s n+L\). The witness works even when all positive data are available, including for adaptive deterministic rules.

For (2) put \(a_n=L/n\). After taking the log of the root in (1) and absorbing bounded terms, the expression is \(-a_n+s\log n+(s+2)\log(1+a_n)\). If \(a_n<s\log n/2\) infinitely often the error cannot go to zero. On the remaining indices the last logarithmic term is bounded below by \((s+2)\log\log n+O_s(1)\), giving necessity. Under (2) use a relaxed tolerance corresponding to replacing \(a_n\) by \(\min(a_n,2s\log n)\). The relaxed tolerance still satisfies (2) and now \(\log(1+a_n)=\log\log n+O_s(1)\). This proves sufficiency within the stated sample budget.

## Constants when \(L/n\to\infty\)

A closer comparison holds in the range relevant to detecting an ordinary radius. Define
\[
 W_n=\frac{(E_n(\delta)/C)^{1/n}\, n^2(s+2)^{s+2}}
              {D\,\eta^{1/n} L^{s+2}} .
\]
Put \(c_*=1\) for the real class and \(c_*=\gamma/(\operatorname{atanh}\sqrt\gamma)^2>.986\), \(\gamma=1/50\), for the holomorphic sector class. Then as \(n\to\infty,\ L/n\to\infty\),
\[
             c_* e^2\ \le\ \liminf W_n
      \ \le\ \limsup W_n\ \le\ 4e^4/\pi^2 .                         \tag{4}
\]
The constants differ by \(4e^2/(c_*\pi^2)\). The upper estimate can be attained as a bound using at most \(m=\lfloor L/(s+2)\rfloor\) nonadaptive samples with exact weights. This is an existence result for the weights. Equation (3) gives a simpler explicit rule for (1).

**Lower estimate.** Work again in normalized units. Choose any \(0<\gamma<1\) for the real class, and \(\gamma=1/50\) for the sector. Put \(a=L/(s+2)\), \(m=\lfloor a/\operatorname{atanh}\sqrt\gamma\rfloor\), \(b=\gamma a^s\), and take the same rational witness with \(\Delta=\eta\). For centers \(y\) on the positive ray or in the allowed sector, every point \(z=bx\) satisfying \(|z-y|\le\gamma\) obeys
\[
 \frac{|w-1|+|w+1|}{2}
 =\frac{1+|z|}{|1+z|}\le \frac{1+\gamma}{1-\gamma},
 \qquad w=\frac{1-z}{1+z}.
\]
To verify this, put \(u=|z|\). At \(u\le\gamma\) use the reverse triangle inequality. At \(u\ge\gamma\) the desired inequality is equivalent to
\[
 \Re z\ge H(u)=\frac{u(1-\gamma)^2-2\gamma(1+u^2)}{(1+\gamma)^2}.
\]
But \(H(\gamma)=-\gamma\) and \(H'(u)\le 1-8\gamma/(1+\gamma)^2\le\cos\theta\) for the above choices, with \(\theta=0\) or \(\pi/6\) respectively. Also \(\Re z\ge |y|\cos\theta-\gamma\ge(u-\gamma)\cos\theta-\gamma\).

The displayed ellipse has parameter \(e^{2\operatorname{atanh}\sqrt\gamma}\), so \(|T_m(w)|\le e^{2m\operatorname{atanh}\sqrt\gamma}\) by writing \(w=(v+v^{-1})/2\) with \(|v|\ge1\). On the disks of radius \(\gamma/b\) the remainder proof for (1) thus costs at most
\[
 \eta\exp(2m\operatorname{atanh}\sqrt\gamma+s(b/\gamma)^{1/s})\le1.
\]
The sign-aligned term of degree \(n\) gives
\[
 |B_n(f)|^{1/n}
 \ge (1+o(1))\eta^{1/n} b\, e^2 m^2/n^2,
\]
since the geometric mean of \(1-j^2/m^2\) over \(0\le j<n\) tends to one for each fixed \(\gamma\). This proves the lower bound at that \(\gamma\), and letting \(\gamma\downarrow0\) after the liminf for the real case yields \(c_*=1\). For the sector bound one may use \(\operatorname{atanh}\sqrt\gamma/\sqrt\gamma\le1+\gamma/(3(1-\gamma))\).

**Upper estimate.** In normalized units set \(m=\lfloor L/(s+2)\rfloor\) and \(r=(\eta/(m!)^s)^{1/m}\). Let \(P\) be any real polynomial of degree less than \(m\) with zero constant satisfying
\[
 |P(x)|\le \eta+(m!)^s x^m,\qquad 0<x\le D\epsilon_0.
\]
The last formula applies to any half-difference of asymptotic polynomials consistent with common data. For such half-differences the elementary coefficient bounds imply
\[
 |P(x)|\le 2(m!)^s x^m\qquad (x>D\epsilon_0)
\]
eventually. Indeed \((j!)^{1/j}\le(m!)^{1/m}\) for \(j\le m\) and \(x(m!)^{s/m}\to\infty\) uniformly in this region. For arbitrary polynomials needed for the finite sampling argument, one can instead use the interpolation bound described below.

Set \(F(z)=P(rz^2)/\eta\). On the real line in the observed interval we have \(|F(t)|\le2\max(1,|t|)^{2m}\). Outside the observed interval the same bound holds for half-differences. For general polynomials there is a fixed extra factor \(C_0^m\) outside \(|t|\le \sqrt{D\epsilon_0/r}\) by expanding \(P(rv)/\eta\) in \(T_j(1-2v)\) on \([0,1]\). Its coefficients are bounded by 4, and \(|T_j(1-2v)|\le(4v)^j\) for \(v\ge1\).

Use the Poisson upper bound for \(\log |F|\) from its real boundary. It follows for polynomials by factoring into linear factors. For \(z=x+iy\), \(y>0\), the Poisson integral of \(\log|t-a|\) equals \(\log|z-a|\) for \(\Im a\le0\), and \(\log|z-\bar a|\ge\log|z-a|\) for \(\Im a>0\). Equivalently first divide by \((z+i)^{2m}\) to obtain a bounded half-plane function and apply the subharmonic mean inequality, adding back the denominator. Reflect for \(y<0\). Thus uniformly at \(|z|=h\to0\)
\[
 \log|F(z)|\le\log2+\frac{4m}{\pi}h(1+o(1)).
\]
Here \(\int_1^\infty(\log t)t^{-2}\,dt=1\), and the extra tail above \(\sqrt{D\epsilon_0/r}\) contributes \(O(m h\sqrt{r/(D\epsilon_0)})=o(mh)\). Take \(h=\pi n/(2m)\). Cauchy at degree \(2n\) gives
\[
 |[x^n]P|^{1/n}
 \le (1+o(1))\eta^{1/n}r^{-1}\frac{4e^2m^2}{\pi^2 n^2}.
\]
As \(r^{-1}\sim e^2m^s\) by Stirling, this proves the upper estimate.

To realize that bound with finitely many measurements, let \(w(x)=\eta+(m!)^s x^m\), and on the \(m-1\) dimensional polynomial space take the symmetric convex hull of the evaluation functionals \(\pm P(x)/w(x)\), \(0\le x\le D\epsilon_0\). This hull is compact and spans the dual. By finite-dimensional separation the coefficient functional belongs to that hull times its norm on \(\sup|P(x)|/w(x)\le1\). Carathéodory's theorem expresses the normalized functional using at most \(m\) nodes. Ignore zero evaluations. Using the same weights on the measured function incurs at most this norm in total error, since the observation and remainder errors at each node sum to at most \(w(x)\).
