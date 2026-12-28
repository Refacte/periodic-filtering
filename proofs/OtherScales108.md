# Slower growth and moving windows

Use the notation and the fixed-site recovery arguments in Sections 1 and 2 of AllWeights108.md.

There is a version which remains informative when all factorial radii are infinite. Let \(w_n\) be a positive nondecreasing sequence with \(w_n\to\infty\), \(w_n=O(n)\) and \(w_{n+1}/w_n\to1\). Put
\[
 R_w(F)=\left(\limsup_n\|F_n\|^{1/n}/w_n\right)^{-1}
\]
with both zero and infinity allowed. For \(1\le x\le K_n\) with \(K_n\to\infty\) and \(K_n=o(w_n)\), replace \(\|F_n\|\) by the maximum of \(\|X_{n,k}\|\) in this window, or of \(|L X_{n,k}|\). In either case the resulting radius for \(S\) equals \(R_w(S_0)\) and for \(V\) equals \(\min(R_w(S_0),R_w(\mathcal H))\).

In particular for \(0<p\le1\), \(w_n=(n!)^{p/n}\) and \(b>0,\ q>1/p\), the same identities hold using the full spatial supremum with weight \(e^{-b x^q}\). The more general window statement also gives tests for growth slower than every fixed positive factorial power, for instance with \(w_n=\log(n+1)\). The borderline \(q=1/p\) is treated in AllWeights108.md for \(p=1\) and in part below for \(0<p<1\).

**Fixed changes of variables.** Work modulo \(\epsilon^{n+1}\) with the absolute sum of coefficients times \(z^j\) at degree \(j\), \(z=R/w_n\). This norm is submultiplicative. For \(0<R<R'<R_w(F)\) the norm of the nonconstant input through \(n\) tends to zero. Indeed the terms are bounded by \(C(R/R')^j\) by monotonicity, and each fixed positive degree tends to zero. An analytic germ at the constant inputs then has uniformly bounded norm by its Taylor majorant. Taking degree \(n\) and letting \(R\) increase proves preservation of a lower radius bound. Apply the inverse for equality when available. A shift by one mesh power preserves the radius because \(w_n^{1/n}\to1\) and \(w_{n+1}/w_n\to1\). The gauge thus preserves it as well. All fixed-site identities and recoveries in Sections 1–2 remain valid for this scale.

**A uniform estimate on a short part of the ray.** Take \(0<R<R'<R_w(S_0)\). For a fixed sufficiently small \(c>0\) let \(m=\lfloor c w_n\rfloor\le n/2\). Restrict first to \(x\le \delta w_n\) where \(0<\delta\le c\) will be chosen smaller. Split the positive changes of the degree-\(n\) truncated state into degrees \(\le m\) and \(>m\). At radius \(2z\) the first part has norm at most
\[
 \sum_{j=1}^{m} (2RC(j+x)/w_n)^j\le\sum_{j\ge1}(4RCc)^j
\]
by the coarse orbit estimate (2) of StripOrbit107.md. Choose \(c\) so this is inside half the common Taylor neighborhood of the forward maps, with room for the mesh. In particular the forward output using just these degrees and the mesh has uniformly bounded norm at \(2z\). Its contribution above \(m\) at \(z\) costs \(C_2\,2^{-m}\). On the remaining room the Taylor majorant also gives a common Lipschitz constant \(A\ge2\) in the truncated norm at \(z\).

Let \(h_k\) denote the norm at \(z\) of degrees above \(m\). Initially \(h_0\le C_3(R/R')^m\). As long as \(h_k\) stays in the remaining room, the previous paragraph gives
\[
 h_{k+1}\le A h_k+C_2 2^{-m}.
\]
Choose \(\delta\) so that \(\delta\log A<c\min(\log 2,\log(R'/R))/2\). Induction now keeps \(h_k\) exponentially small in \(w_n\) throughout \(x\le\delta w_n\). This argument reinserts the true low coefficients at each step. Bounding the entire change by multiplication by \(A\) at every step would not suffice. Taking degree \(n\) proves the required upper rate on any stated window. The subtraction of \(t_k\Delta\) is bounded at the common lower radius of the initial state and the displacement. The opposite estimates follow from the fixed observations, including when the desired radius is zero. No unknown positive lower bound is assumed in this last case.

**Remote positions for power scales.** For \(w_n=(n!)^{p/n}\asymp n^p\), \(q>1/p\) and \(x\ge\delta w_n\), the coarse estimate gives
\[
 \frac{(e^{-b x^q}\|S_{n,k}\|)^{1/n}}{w_n}
 \le \frac{C(n+x)}{w_n} e^{-b x^q/n}.
\]
The right side tends uniformly to zero. For the term involving \(n\) use \(x^q/n\ge c_\delta n^{pq-1}\), and for the term involving \(x\) absorb half the exponential using \(\sup_{x>0} x e^{-b x^q/(2n)}=O(n^{1/q})\). The fixed pair is still visible because its weights are constant. For \(V\) subtract the bounded tangent times the displacement as before. This proves the second assertion.

The fixed-site observations can also be replaced by analytic changes of the finite-chain data whenever their error has zero root limit. A sufficient rate test for physical divergence is a strictly smaller omitted-displacement radius than centered radius on any one of these scales. The strict comparison is necessary for this inference from a difference of the two measured radii. No separation is assumed or established here.


## A uniform upper bound through the borderline

Suppose now \(w_n=o(n)\) under the preceding hypotheses and \(R_w(S_0)>0\). Then \(\mathfrak b(S_0)=\infty\) by Stirling. For any \(0<R<R_w(S_0)\), \(0<\rho<2\pi\), one has, uniformly for \(n\ge1\), \(x\ge1\),
\[
 \|S_{n,k}\|\le C_{R,\rho}
       \max\{w_n/R,\ x/\rho\}^{n}.                                      \tag{A}
\]
For \(V\) use \(R<\min(R_w(S_0),R_w(\mathcal H))\). Both estimates pass to a fixed row.

First, for every \(\eta>0\) and \(\rho'<2\pi\), one has
\[
 \|S_{j,k}\|^{1/j}\le \max(C_\eta,\eta j,\ x/\rho').
\]
Otherwise take a violating sequence with norms tending to infinity and pass to a limit of \(x/j\) in the extended half-line. At infinity the direct bound of Section 452 with an intermediate larger radius excludes the violation. In every remaining case \(j\to\infty\). At limit \(s\in(0,\infty)\), the spatial radius at \(b=1/s\) from AllWeights108.md and Stirling give \(\limsup\|S_{j,k}\|^{1/j}/j\le s/(2\pi)\), impossible. At zero use any fixed \(b\) to give the upper bound \(1/(2\pi\mathrm e b)\), then increase \(b\) without bound. Constants may depend on \(\rho'\) as well.

For a target \(X\ge x\) set \(z=\min(R/w_n,\rho/X)\) and truncate through degree \(n\). Choose \(R<R'<R_w(S_0)\), \(\rho<\rho'<2\pi\), and \(d>0\) with \((1+d)\rho<\rho'\). Take \(A\) so large that
\[
 A\min(\log(1+d),\log(R'/R))>2\log M,
\]
where \(M\ge 2\) is the common Lipschitz constant of the forward maps within a fixed small Taylor neighborhood. Set \(m=\lfloor A X\rfloor\) and next choose \(\eta A\le1/\rho'\). For all large \(X\) the terms with \(1\le j\le\min(m,n)\) at every position \(x\le X\), measured at \((1+d)z\), have the summable majorant \(((1+d)\rho/\rho')^j\). Each fixed degree tends uniformly to zero by Section 452, since \(\sup_{x\le X}\|S_{j,k}\|=O_j(1+X^{j-1/2})\). Hence the low part and mesh are uniformly small. The high part costs \(O((R/R')^m)\) initially and satisfies
\[
 h_{k+1}\le M h_k+C (1+d)^{-m}.
\]
As before the bound holds on the fixed neighborhood and closes there by induction, since \(M^X\) times either error tends to zero. If \(m\ge n\) the high part is empty. Thus the truncated norm is bounded independently of \(X,n\) for all large \(X\). Take \(X=x\), treating the remaining finite positions by fixed-site radii. This proves (A).

At \(w_n=(n!)^{p/n}\), \(0<p<1\), the borderline weight \(e^{-b x^{1/p}}\) therefore gives radius at least
\[
 \min\{R_w(S_0),\,2\pi(b/p)^p\}
\]
and at most \(R_w(S_0)\), with the corresponding replacements for \(V\). Indeed maximize \(x e^{-b x^{1/p}/n}\) at \(x=(pn/b)^p\), and use \(w_n\sim(n/\mathrm e)^p\). In particular the bound is exact whenever the fixed-site radius is at most the displayed moving threshold. It is also exact if the fixed-site radius is zero by the fixed observations. A matching lower rate for the moving contribution in general would require a further argument.


## What ordinary convergence of the fixed pair would entail

For a scalar row or the vector norm, use the supremum on the closed ordinary disk \(|\epsilon|\le\rho/x\), assigning \(+\infty\) when the germ has no holomorphic extension to a neighborhood of this disk. If \(S_0\) converges ordinarily, then for every \(\rho<2\pi\) and all sufficiently large \(x\) the centered pair is holomorphic on this disk and
\[
 \sup_{|v|\le\rho}\|S_k(v/x)\|=O_\rho(x^{-1/2}).
\]
Indeed the proof of (A) applies directly at \(z=\rho'/X\) with \(\rho<\rho'<2\pi\), since the ordinary initial tail in that norm is at most \(C 2^{-m}\) for large \(X\). This gives bounded norm through every \(n\), uniformly at \(X=x\). Now use Section 452 on degrees through \(c x\), with a radius strictly between \(\rho\) and \(2\pi\), and the exponentially small geometric factor \((\rho/\rho')^{cx}\) for the rest. The constant term obeys the critical chart bound. Conversely convergence of a single full pair at any fixed site gives convergence of \(S_0\) by analytic inversion.

For **every** \(\rho>2\pi\) and every fixed nonzero real row \(L\), in contrast, one has under \(\mathfrak b(S_0)=\infty\)
\[
 \lim_{k\to\infty}\frac1x
 \log \sup_{|\epsilon|\le\rho/x}|L S_k(\epsilon)|=+\infty.
\]
If a subsequence had suprema at most \(e^{C x}\), Cauchy would give
\[
 |L U_k(t)|\le (x/\rho)e^{Cx+x|t|/\rho}
\]
on that subsequence for all \(t\). Since \(R_0=\infty\), the logarithmic indicator limit in AllWeights108.md holds on every compact disk. For sufficiently large fixed \(T\), \(C+T/\rho<T/(2\pi)\), and the bound gives a strict deficit on a disk about \(iT\). This contradicts that limit even on a sparse subsequence.

When \(V_0\) converges ordinarily the same inner and outer conclusions hold for \(V\), since both \(S_0\) and the displacement converge ordinarily and \(t_k\Delta\) is uniformly bounded on these shrinking disks. The outer conclusion alone also holds under \(D=\infty\) using the transform of \(V_k\) and the bounded correction \(t_k\mathcal B\Delta\) on each fixed compact Borel disk. The contradiction uses an upper bound on \(L U_k\) after adding this correction back. One can take \(C\ge0\).

These statements give an exact transition for ordinary disk bounds conditional on initial convergence. They do not assert that every fixed-site Taylor series has its first singularity at \(2\pi/x\). Growth exceeding each fixed exponential on the larger disks would also satisfy the outer conclusion.

