# A sharp collar radius from a competing coefficient at order 464

[Theorem 148](Further115.tex) · [Boundary hypotheses and audit](Norms116.md) · [Rational checker](../computations/critical116.py) · [Transcript](../computations/critical116.log) · [Derivative envelopes](Derivative116.md)

Use the exact eleven-term comparison of Theorem 148 with \(C=.0485\), \(c_n^*=U_n^*-w_nG_n\), \(m=n-2\) and \(b=L-K\). Assume the contour hypotheses with the junction clarification in the audit. The following result concerns analytic residuals in this class. It requires the numerical coefficient bounds of Theorem 144 and supplies no physical value of \(E\) or \(J\).

**Proposition.** Set \(M=|c_{229}^*|\) and
\[
 \rho_c=(M/c_{464}^*)^{1/235}.
\]
Then
\[
 1.00368728<\rho_c<1.00368729,\qquad
 46.048\cdot10^9<M<46.050\cdot10^9.
\]
At every \(\rho\ge \rho_c\), the single inequality
\[
                         \rho^{-227}E+J<M
\]
suffices for \(N_{\rm alt}=230\). This is the exact threshold radius for this particular universal implication. The original factor \(\kappa_\rho\) can be omitted here because the two error contributions admit separate lower comparisons for the available margin.

**Proof.** Write \(A_m=|c_{m+2}^*|\) and \(r_m=(227)_{11}/(m)_{11}\). By the proof of Theorem 148,
\[
 |[z^m]D_*|\le \rho^{-m}E+r_m J.
\]
Every \(A_m\ge r_m M\). This is equality at 227. From 228 onward \((m)_{11}c_{m+2}^*\) increases along each parity and the two starts already exceed \((227)_{11} M\). It remains to prove
\[
                        \rho^{m-227} A_m\ge M
                        \qquad (m\ge227).
\]
This suffices since dividing the first bound by \(A_m\) then gives a number at most \((\rho^{-227}E+J)/M\).

Use \(r=1.00368728,\ R_1=1.00368729\). Put \(h=M/b\) with the lower and upper enclosures \(h_0,h_1\) produced by the first baseline margin in [derivative116.py](../computations/derivative116.py) divided by 225. Use the same \(\alpha_j\) as [the derivative note](Derivative116.md), and set
\[
 P_\ell(m)=1+\frac{\alpha_1-\ell}{m}
                        +\sum_{j=2}^{10}\frac{\alpha_j}{(m)_j}.
\]
For \(m\ge238\), \(c_{m+2}^*/b\ge P_1(m)\). For \(m\ge268\), one may use \(\ell=2^{-30}\) in place of one. These are exactly the derivative minorants divided by \(p_{m+2}\). The proof uses \(mCg_{m+2}<2^{238-m}\). The finite rational checks prove the required lower comparison at \(r\) for \(228\le m\le237\) directly and for \(238\le m\le267\) using \(P_1\).

For \(m\ge268\), define \(F(m)=r^{m-227}P_{2^{-30}}(m)\). Every reciprocal falling factorial is log-convex, since the second derivative of its log is \(\sum_{i=0}^{j-1}(m-i)^{-2}\). The positive combination is log-convex. In the integer case this follows by bounding the midpoint of each term by the geometric mean of its neighbors, summing and applying Cauchy–Schwarz. Multiplication by a positive geometric sequence preserves this property. Thus the consecutive ratios of \(F\) increase weakly.

The three central checks in [critical116.py](../computations/critical116.py) yield
\[
 F(461),F(463)>h_1,\qquad
 F(462)\le r^{235}c_{464}^*/b<h_0,\qquad
 R_1^{235}P_{2^{-30}}(462)>h_1.
\]
For the middle upper bound even the positive geometric subtraction may be omitted. The ratio inequalities imply \(F(m)>h_1\) at every other integer \(m\ge268\). This comparison holds for both parities without extending a parity-dependent sequence to the reals. The sole remaining condition is \(\rho^{235}c_{464}^*\ge M\), which is exactly \(\rho\ge\rho_c\). This proves the implication.

For \(1<\rho<\rho_c\), take the entire residual \(-c_{464}^*z^{462}\). Then \(J=0\), \(E=\rho^{462}c_{464}^*\), and the displayed budget passes while \(x_{464}=0\). An arbitrary polynomial of degree at most 226 can be added if a low prefix is prescribed. Such perturbations preserve every available logarithmic coefficient of the eleven-term comparison and the asymptotic remainder. They need not preserve the nonlinear physical recurrence. This proves sharpness in the analytic comparison class.

At the threshold radius the strict budget also matters. At equality the same example gives a zero at 464. For \(\rho>\rho_c\) the separate outer and cut comparisons are both strict for \(m>227\). The closed budget \(\rho^{-227}E+J\le M\) then suffices since it permits at most a zero at 229, compatible with the definition of the onset.

