# An analytic comparison problem with a divergent regular series

This is the proof of Theorem 101. It tests whether the two-cycle identity and exponential control on shrinking disks should force convergence of the regular series. The example is constructed for that purpose. It is not the physical system of the paper.

Fix \(a>0\), write \(r=e^{-a}\), and for positive \(h\) put
\[
 q_h(y)=\frac h{e^{hy}-1},\qquad
 G_h(y)=\sum_{j\ge0} r^j q_h(y+j).
\]
Use \(q_0(y)=1/y\). On the positive real ray \(G_h\) is strictly decreasing from infinity to zero, so \(G_h(Y(h))=1\) has exactly one solution. At \(Y_0=Y(0)>0\), \(G'_0(Y_0)<0\). Introduce the local analytic step in two coordinates
\[
 X=-\xi\left(e^h+\frac{e^h-1}{h}\xi^2\right)^{-1/2},
 \qquad U(T)-rU(T_+)=\xi^2,\qquad U(T)=2T-T^2.
\]
It is invertible near zero in either direction by the implicit function theorem. The backward propagation is contracting by \(r\) in the transverse \(U\) coordinate. The local shift satisfies \(X^2=q_h(y+1)\) at \(\xi^2=q_h(y)\). The nonconstant two-cycle has \(\xi=\pm\sqrt{-h}\) and \(U=-h/(1-r)\). Its double derivative is triangular with eigenvalues \(e^{2h}\) and \(r^{-2}\), since at \(\xi^2=-h\) the substitution has derivative \(-e^h\). Thus the forward logarithmic quotient is exactly \(1/2\).

**The fold is a radius.** On the selected branch, \(U=G_h(y)\), with \(T=1-\sqrt{1-G_h(y)}\). In the physical variable \(v=\sqrt h e^{-hy/2}\) we have
\[
 \xi=v(1-v^2/h)^{-1/2},\qquad
 G_h=\sum_{j\ge0} r^j\,\frac{v^2 e^{-hj}}{1-v^2 e^{-hj}/h}.
\]
All these coefficients are nonnegative. The positive argument with \(G_h=1\) lies strictly inside the pole \(\sqrt h\). At every smaller modulus \(|G_h|<1\), and the derivative at the positive crossing is nonzero. The radius is exactly \(\mathscr R_h=\sqrt h e^{-hY(h)/2}\). Its regular logarithm in the paper's mesh parameter is
\[
 \log(\mathscr R_h/\sqrt\epsilon)=\tfrac12\log(h/\epsilon)-\tfrac12 hY(h),\qquad
 \epsilon=1-e^{-h}.
\]
There is no logarithmic drift after normalization. The fold is simple in the stationary variables since \(U''=-2\).

**Upper estimate.** On a small complex disk about \(Y_0\), the summand \(r^j q_h(y+j)\) is holomorphic for \(|h|\le c/(1+j)\) and costs \(O(r^j/(1+j))\), since \(t/(e^t-1)\) is analytic at zero. On the positive real parameter ray the omitted tail has the same bound by \(|e^{h(y+j)}-1|\ge h(\Re y+j)\). Partial sums are uniformly close to \(G_0\) for large length and sufficiently small such disks, by Cauchy and summation, also after a spatial derivative on smaller disks. Their selected roots are analytic on these disks by a contraction about \(Y_0\) using the inverse of \(G'_0(Y_0)\). Two successive roots differ by \(O(r^j)\), and the true root differs from the finite one by the same order on the positive ray. Part 6 of [Regular105](Regular105.md) now gives a Gevrey-one expansion for \(Y\). The formal equation is obtained by coefficientwise summation and composition, justified at each fixed order by the same tail bound and Cauchy in \(y\).

**Why no smaller Gevrey order suffices.** Write \(t/(e^t-1)=\sum_{k\ge0}g_k t^k\) and \(M_l=\sum_{j\ge0} r^j(j+Y_0)^l\). The following estimates follow by subtracting simple poles:
\[
 |g_k|\le C(2\pi)^{-k},\qquad |g_n|\ge c(2\pi)^{-n}\quad(n\ \text{large even}),
 \qquad c\,l!a^{-l}\le M_l\le C\,l!a^{-l}.
\]
For the first two estimates subtract the polar parts at \(\pm2\pi i\), with residues \(\pm2\pi i\). Their contributions to \(g_n\) add for even \(n\), with analytic remainder on any disk of radius strictly below \(4\pi\). For the last, the exponential generating function \(e^{Y_0 t}/(1-e^{t-a})\) has pole \(e^{aY_0}/(a-t)\) with the other poles strictly farther away. The two-sided estimates extend to small nonnegative \(l\) by positivity.

Suppose \(\widehat Y=Y_0+V\) has \(|[h^m]V|\le C B^m(m!)^s\) for some \(0\le s<1\). The equation at order \(n\) is the coefficient of
\[
 G_0(Y_0+V)-1+\sum_{k\ge1}g_k h^k\sum_{j\ge0}r^j(j+Y_0+V)^{k-1}.
\]
The term \(k=n\) is \(g_n M_{n-1}\). For large even \(n\) its modulus is bounded below by a fixed positive multiple of \((2\pi)^{-n}(n-1)!a^{1-n}\).

For \(m\ge l\ge1\),
\[
 |[h^m]V^l|\le C^l B^m(m!)^s\binom{m-1}{l-1}
\]
by the number of positive compositions and \(\prod m_i!\le m!\). Hence the term \(G_0(Y_0+V)-1\) costs \(O(B_1^n(n!)^s)\) by its convergent Taylor expansion in \(V\). This is negligible on the last lower scale. For \(1\le k<n\) set \(m=n-k\). Expand the power and use
\[
 \binom{k-1}{l} M_{k-1-l}\le C\, (k-1)!a^{1-k}\frac{a^l}{l!}.
\]
Summing over \(1\le l\le\min(k-1,m)\) and absorbing the composition count into a fixed exponential, the ratio of the \(k\) contribution to the lower scale is bounded by
\[
 C B_2^m (m!)^s\frac{(n-m-1)!}{(n-1)!}
 \le \frac{C B_2^m}{(m!)^{1-s}} .
\]
The right side is summable in \(m\). For each fixed \(m\ge1\) the expression on the left tends to zero. Extend by zero for \(m\ge n\) and sum by dominated convergence. No other terms can cancel the leading contribution for large even \(n\), a contradiction. The same reasoning excludes ordinary convergence as the case \(s=0\).

Gevrey upper bounds of coefficient order \(s\ge0\) are preserved under analytic changes of variable fixing zero. Indeed in \([x^n]F(g(x))\) use only the first \(n\) coefficients and bound \([x^n]g(x)^k\) by \(C^k D^n\) on a fixed circle. The inverse change works in the same manner. Removing or adding one power of the variable preserves the order since polynomial losses are absorbed in the exponential base. Therefore the regular logarithm has exact Gevrey order one in \(\epsilon\), with radius zero. The upper estimate for the actual remainder follows also by using the same analytic partial sums composed with \(h(\epsilon)\).

For contrast the decoupled fold \(G_h=q_h\) gives \(Y=\log(1+h)/h\) analytic at zero. That scalar comparison is used only to illustrate the role of the tail. The example with positive \(r\) shows that analyticity of the two-cycle multiplier quotient and exponential convergence of finite chains on shrinking disks, even at a genuine simple radius fold, do not imply convergence of the regular coefficients. Any stronger conclusion for the physical filter must use additional structure.
