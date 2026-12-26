# The regular expansion under stress and the physical terminal sensitivity

Research proof. **Theorem 100 survives** under its stated earlier analytic inputs. The coefficient estimates by themselves allow both convergence and divergence. Below I give a line review and prove Theorem 103, including a replacement for the long-degree orbit bounds, the actual sensitivity at the stationary fold, and shorter coefficient extractions. All unnumbered line references count blank lines. Write [T](../paper/Regular105.tex) for the manuscript, [R](Regular105.md) for its supplement and [I](Identity-review105.md) for the exact gauge proof.

## I. Line review of Theorem 100

The map at the current and delayed arguments is \(\mathcal C_h(f)+\mathcal B_h(f_+)=0\), with constants subtracted as in [Infinity100, lines 42–55](Infinity100.md). Its arguments are width excess and center, in this order. Use the physical rate branch, \(h=-\log(1-\epsilon)\), \(\mu=e^{-h/2}\), \(z=-\mu\), \(r=e^{-4\alpha(h)}\), \(X=X_h\) the signed shift, \(\sigma=(2b-1)/h\), and \(b=\beta(-\epsilon)\). Norms of vectors are maximum norms and matrix norms are maximum absolute row sums. Analytic statements use fixed bounded-height strips far to the right unless specified otherwise. All sector bounds may depend on the chosen closed subsector of \(|\arg h|<\pi/2\), its modest enlargement, and the strip. They are uniform in the chain length and truncation order where asserted.

**T 120–134, R 7–22, I 105–130, 193–203.** The map \(h\mapsto\epsilon=1-e^{-h}\) has derivative one at zero. From [Cycle104, 52–76](Cycle104.md), \(b-b_m=O_m(h^{m-1})\), where \(b_m=(1+h\sigma_m)/2\) is the degree-\(2m\) normalization. Subtracting \(1/2\) before dividing by \(h\) makes \(\sigma\) regular. From [Shift102, 48–56](Shift102.md), it is **\(h t_3\)** that extends holomorphically and is nonzero at zero. This follows from \(h t_3=b_m/\ell_m^2\) on the positive ray and identity of these germs for all sufficiently large fixed \(m\). Consequently the branch \(\ell_*=(b/(h t_3))^{1/2}\) positive at zero exists, \(\ell_*-\ell_m=O_m(h^{m-1})\). The critical value is \(\ell\). The prescribed radius is \(\ell_*h^b e^{-h\Omega_*/2}\). Taking the logarithm and using \(\log h=\log(h/\epsilon)-\log(1/\epsilon)\) gives R 20 including its sign. The translation of the degree-60 fold in R 22 has the indicated plus signs by equating the two exponential arguments. It tends to zero. Multiplication by \(h\) and the locally invertible mesh change preserve ordinary convergence of the formal fold series. This test does not identify any possible flat difference from the actual function.

**T 136–148, R 24–39, I 132–146.** The sector for the construction is chosen slightly larger than the image of the requested one. Order one uses the nonzero first row of the kernel, fixing the center. At order \(j\ge2\) the pencil is \(M_h(z^j)=C_0+z^jB_0\) at equilibrium. Its roots as a function of the scalar argument are \(z,-1/(r\mu)\), separated uniformly. At odd \(j>1\) the first factor vanishes simply in \(h\), at even \(j\) it does not vanish. To avoid a circular division, first work on a punctured germ at fixed \(j\). Compare to [Orders103, 19–21](Orders103.md) with \(2m\ge j\). The difference in \(\sigma\) costs \(O_m(h^{m-2})\). Each inversion loses at most one power at odd degrees above one. The lower bound \(m-2-\lfloor(j-1)/2\rfloor\) on agreement follows inductively, taking \(m\) large enough that all lower differences have positive order. All fixed \(j\) singularities are removable. Arbitrarily high agreement of the cubic coefficient with zero makes it identically zero. Only now use \(|h|=\kappa/j\). At odd \(j\ge3\) the first gap is at least \(e^{-\kappa/2}(j-1)\kappa/(4j)\) for small \(\kappa\) by Taylor's inequality for \(\exp\). At even \(j\) the gap tends uniformly to 2 as \(\kappa\downarrow0\). No other zero enters the closed disk, and the lower-degree disks contain this one. The determinant leading coefficient and second gap stay away from zero. The adjugate argument on each circle is valid.

**T 152–165, R 39–45, I 148–189.** On \(|\xi|=a_0/\sqrt j\), \(|X/\xi|^i\le\exp(i(|h|/2+C|\xi|^2))\) is bounded for \(i\le j\). The inequality \(j!/i!\ge(j/e)^{j-i}\) follows by averaging logs of the largest factors. Multiplying the Cauchy bound by \(W_i/W_j\) with \(W_j=P D_0^{j-1}\sqrt{j!}\) now gives a geometric bound. The \(j-1\) contribution vanishes by parity so the off-diagonal loss is even \(O(D_0^{-2})\), stronger than T 158 needs. The shifted lower coefficients have the same bound up to a fixed constant. The convolution estimate follows for \(j\ge4\) from \(2/\sqrt j+(j-3)/\sqrt{\binom j2}<4\), with \(2,3\) direct. Induction yields the \(p\)-fold factor \((4P/D_0)^{p-1}\). A common analytic neighborhood bounds nonlinear inputs of order \(p\) exponentially in \(p\). Choose \(D_0\) after the pencil inverse bound and then \(a_*\) after \(D_0\). The maximum principle applies to the solved coefficients. On \(|h|\le\kappa/m,\ |\xi|\le a_*/\sqrt m\), successive majorant terms have ratio at most \(2D_0 a_*<1/2\), also at \(X(\xi)\). The defect vanishes through degree \(m\), giving R 41–43 by Schwarz. The nested estimates follow from identical coefficients on the shared degrees. No positive common radius in \(\xi\) for an infinite chart at \(h=0\) has been used.

**T 167–173, R 49–61.** Put \(x=\Re y,\ a=\Re h,\ d=e^{-ax},\ \phi=(1-d)/a,\ T=d/\phi\), with their limiting values at zero mesh. On the strip \(\Re(hy)\ge ax/2\) for large \(x\) since \(|h|\le C_\theta a\). The argument of \(p_0=(1-e^{-hy})/h\) stays a fixed distance from the cut. One has
\[
 c_\theta\phi\le |p_0|\le\min(|y|,2/|h|)\le C_\theta\phi .
\]
Use the integral representation for the first upper bound and \(\phi\asymp\min(x,1/a)\). The logarithmic correction maps the specified disk into itself with derivative \(O_\theta(1/|p_0|)\). The fixed point depends holomorphically on the variables by local uniqueness and strict interior inclusion. In the full disks \(|h|x\le c_0\) one can directly use the same argument with \(p_0=y(1+O(c_0))\) and \(U=p_0+O(\log x)\). Thus
\[
 u=e^{hy}U=x(1+O(c_0)+O((1+\log x)/x)),\qquad \xi_\pm=\pm u^{-1/2}.
\]
Choosing \(c_0\) small and then \(x\) large gives \(1.02/x\) for the square bound. The shift from [Chart102, 9–14 and 112–120](Chart102.md) persists by the identity theorem, first in \(y\) on a common strip, then in \(h\). For real \(h>0\) at unbounded imaginary heights use \(\Re p_0\ge\phi\) and keep the full half-exponential in \(\xi_\pm=\pm e^{-hy/2}/\sqrt U\). The estimate \(|p_0|\lesssim\phi\) above is only needed for bounded heights.

**T 176–188, R 63–74.** In the inherited frame the negative diagonal at zero input is \((-e^{h/2},-r\mu)\). The slow row's linear term at \(h=0\) vanishes by [Infinity100, 67–90](Infinity100.md). The implicit current input differs from the center polynomial at zero delayed correction by the defect order, which does not change these first two derivatives. The fast row stays strictly below one. The mixed first-row difference costs \(O_L(|h||\xi|)\) by holomorphy. The constant term retains its exact modulus \(e^{a/2}\), hence the asserted \(1+.6a+KT\) after fixing the sector, the quadratic norm bound, \(\nu\), \(L\), and only then enlarging the abscissa and reducing the mesh. In particular the \(|h||\xi|\) term is absorbed using the sector bound, and \(E/T=\phi^{1-\nu}\). At \((a,T)=(0,0)\) the partial derivatives of the normalized gain minus its upper bound are \(-.2\) and \(K-\nu+2\), strictly negative. Dividing the free term by \(ET\) gives precisely the powers of \(d,\phi\) in R 74. The contraction at criticality uses products along the orbit because a uniform supremum gap is unavailable. The earlier critical solution is compared with gain \(1+6/x\) and error \(O(x^{-20})\). For positive mesh the lift with all heights is periodic after \(4\pi i/h\). As \(x\to\infty\), \(U\to h^{-(1+h\sigma)}\), and the correction is \(O_h(e^{-hx})\). Its center germ in \(e^{-hy/2}\) has first coefficient \(\ell_*h^b\). Triangular uniqueness as in [Chart102, 144–148](Chart102.md) proves physical identification. Part II below replaces the inherited derivative enclosure by an exact tangent calculation on the distant strip.

**T 190–201, R 78–92.** The infinite tail applies on the sector and at \(h=0\). A full parameter disk is used up to the finite terminal block only. This distinction is essential when interpreting T 191. Choose \(A\) large, then the disk constant \(c\) small, then \(m_0\) large. At \(x=Am+O(1)\) one has \(\phi\gtrsim m\) uniformly for \(|h|\le c/m\) in the sector, and \(\phi\) increases at later points. Thus the degree-\(m\) proposal differs from its low-degree prefix by \(o(E)\) uniformly there. The arguments for the one-step defect and for both inputs stay in the inverse chart. The product bound follows from \(T\le1/x\), Bernoulli's inequality and telescoping \(\prod_i(1+1/(x+i))\). The two bounds for the ratio of \(T\) follow from monotonicity of \(\phi\) and of \((e^v-1)/v\). With \(\gamma=(m+1)/2\), assigning one power to offset exponential growth leaves exponent \(K'+1-\gamma<-1\) in the series. The integral comparison gives \(1+x/(\gamma-K'-2)\), uniformly bounded. The remote term disappears for each positive \(a\) before taking uniform bounds. At criticality the already selected solution can be compared using polynomial gain and \(O(x^{-20})\) error. No unproved exchange of those limits is needed.

**T 205–213, R 96–109.** On the full disk the inherited critical quadratic number \(19/4\) follows from the strict numerator bound 19 divided by the lower denominator 4 in [Infinity100, 94–112](Infinity100.md). The rounded displayed bound 5 there would also suffice. The \(O(|h|)\) term is small on the \(1/x\) scale by \(x|h|\lesssim c A\). The margin between 7 and 18 absorbs the forcing. The sector orbit enters this tube after enlarging the seed since \(E\le 2^\nu x^{-\nu}\) in this range and \(\nu\ge20\). The extra terminal block is fixed in length. Transporting the consecutive proposals and the true sector solution incurs only polynomial loss. For a common neighborhood of the critical seed one may telescope from a fixed large chain on the shrinking disks, or use \(O(m|h|)\) from Cauchy on half the original parameter disk. In the latter method the derivative bound must be taken **before** the final reduction of radius. Transfer ends at regular delayed data as in [Orders103, 94–106](Orders103.md). Spatial Cauchy estimates use smaller disks. For the final collision, solve the pair \((F,F_T)=0\) with determinant \(F_y F_{TT}\ne0\) after elimination of the current width. The \(T\) in this pair denotes the center coordinate, not the weight. [Contour100, 71–86](Contour100.md) supplies the regular delayed disk and simple stationary root. The inverses and derivatives vary on a fixed neighborhood, so (4) survives the stationary solve and analytic mesh change. The proof does not form a spatial derivative of an individual colliding root.

**T 214–222, R 113–130.** All Taylor coefficient sums are absolutely convergent by Cauchy and the exponential moment inequality. With \(M=\lfloor c_1/(2|\epsilon|)\rfloor\), retained increments satisfy \((m+1)|\epsilon|/c_1\le1/2\), omitted increments the reversed strict inequality. The fixed initial function must be included once. The omitted polynomials are bounded as written, and \(e^{-u}\le p!u^{-p}\) absorbs the sector error including a harmless factor \(e^{a_1}\) from the floor. The coefficients agree by uniqueness along the positive ray. The factor \(\log(1/\epsilon)\) was subtracted exactly. The Borel radius and exponential truncation follow from the coefficient bound and \(p!\le p^p\). The coefficient estimate in T 220 follows by splitting the exponential and has zero root limit. Part III improves this cutoff. The numerical comparison R 134–141 only probes finite coefficients. Agreement at several terminal distances with a shared truncated polynomial cannot establish convergence or divergence.

## II. Theorem 103. Sharp transfer to the physical fold

Keep the hypotheses and physical branch of Theorem 100, including the compact regular path up to the **delayed** collar and the simple stationary Jacobian there. This result concerns the selected analytic fold. No comparison of moduli of complex singularities is assumed. Use a fixed closed subsector of \(|\arg h|<\pi/2\), small \(h\ne0\), also admitting \(h=0\) as a separate critical case. On a strip of fixed bounded height far to the right use both characters with
\[
 y_i=y+i,\quad x_i=\Re y_i,\quad x=x_0,\qquad
 \xi_i=\xi_{(-1)^i\varepsilon_0}(y_i),\qquad
 \dot\xi_i=\partial_y \xi_i,\qquad \varepsilon_0\in\{+,-\}.
\]
Here \(i\) in \(y+i\) is a nonnegative integer index. Let \(D_i\) be the derivative at fixed \(y,h\) of an implicit step from the delayed correction to the current correction in the analytic frame specified below. Write \(\mathscr D_{0,j}=D_0\cdots D_{j-1}\). Derivatives may be taken anywhere inside the specified correction tubes. Then uniformly in \(j\ge0\),
\[
 \|\mathscr D_{0,j}\|_\infty
   =\left|\frac{\dot\xi_0}{\dot\xi_j}\right|
        (1+O_\theta(x^{-1/2}))
   \le C_\theta e^{a j/2}(1+j/x)^{3/2}.                              \tag{1}
\]
At \(h=0\) the right-hand scale is sharp, with
\[
 \|\mathscr D_{0,j}\|_\infty=(1+j/x)^{3/2}(1+O(x^{-1/2})).
\]
On the full small disk \(|h|(x+j)\le c_0\) for a finite chain the upper bound \(C(1+j/x)^{3/2}\) holds. A fixed polynomial of degree ten suffices to define the moving frame for all these statements.

For the **exact orbit**, fix an integer \(k\) large enough that \(y=\Omega_*(h)+k\) is on the distant strip and choose its character from the plus fold. The finite path of length \(k\) is assumed regular except for the terminal stationary solve at the fold. Perturb the terminal pair by \(P_j w\) at \(y_j\), measured in the frame below. More precisely, give a holomorphic perturbation on a disk of the terminal data and use its value \(P_j w\) at the unperturbed \(y_j\). Then the first variation of the fold location is
\[
 \delta\Omega_*
  =-\frac1{\ell_*(h)\dot\xi_j}
     \left(e_1^t+O_\theta\left(x_j^{-3/2}
                 +|r|^j|\dot\xi_j/\dot\xi_0|^2\right)\right)w.           \tag{2}
\]
Here and below \(e_1,e_2\) are the two coordinate vectors. The row error is in the dual norm. In particular at criticality the first-coordinate sensitivity is asymptotic to \(2\operatorname{sgn}(\xi_j)x_j^{3/2}/\ell\). The second-coordinate sensitivity is bounded. There is an exactly specified transverse direction with exponentially decreasing response. With higher but fixed degrees in the frame the second-coordinate response at criticality can be made \(O(x_j^{-p})\) for any prescribed \(p\). This last statement changes the direction with the chosen accuracy.

### Proof of the moving frame

Let \(F_L(\xi)\) be the polynomial pair from the exact gauge of I with \(L=10\). Write \(C(Z)=\mathcal C'_h(Z)\), \(B(Z)=\mathcal B'_h(Z)\), holding \(h\) fixed. Take the matrix
\[
 V(\xi)=\big(F_L'(\xi)/\ell_*(h),\ p_2(h)\big)
\]
whose second column is the analytic fast eigenvector of \(C(0)^{-1}B(0)\) at \(r\mu\), normalized with width component 1 as in [Chart102, 52–57](Chart102.md). The first column at zero is the slow eigenvector at \(1/\mu\). Both \(V,V^{-1}\) are uniformly bounded near zero. Define
\[
 A(\xi)=(C(F_L(\xi))V(\xi))^{-1} B(F_L(X))V(X).
\]
Differentiating the order-\(L+1\) residual with respect to \(\xi\) gives
\[
 A(\xi)e_1=-e_1/X'_h(\xi)+O_L(|\xi|^L).
\]
Indeed all quantities are joint holomorphic germs, \(X'_h(0)=-\mu\ne0\), and the polynomial solves the low orders exactly.

Use \(P(\xi)=V(\xi)S(\xi)\) with \(S=I+g(\xi)e_1e_2^t\), \(g=g_1(h)\xi+g_2(h)\xi^2\). The first entry of the second column in \(S(\xi)^{-1}A(\xi)S(X)\) is
\[
 A_{11}g(X)+A_{12}-g(\xi)(A_{21}g(X)+A_{22}).
\]
Its degree-\(q\) coefficient contains \(g_q\) with factor \(\mu^{-1}(-\mu)^q-r\mu\). For \(q=1,2\) these factors are nonzero near zero because \(0<r(0)<1\). Eliminate both coefficients exactly in increasing degree. The first-column estimate persists. Denote \(P_i=P(\xi_i)\). In these coordinates the actual one-step equation reads
\[
 \mathcal C_h(F_L(\xi_i)+P_i\Psi_i(w))
 +\mathcal B_h(F_L(\xi_{i+1})+P_{i+1}w)=0.
\]
Its current inverse exists and is uniformly bounded near zero. The zero-input defect gives \(\Psi_i(0)=O_L(|\xi_i|^{L+1})\). The derivative \(D_i=\partial_w\Psi_i(w)\) differs from \(-S(\xi_i)^{-1}A(\xi_i)S(\xi_{i+1})\) by \(O_L(|\xi_i|^{L+1}+\|w\|)\). Thus with \(J_i=X'_h(\xi_i)D_i\),
\[
 \|J_i\|\le1+C_L(|\xi_i|^3+\|w\|),\qquad
 J_i e_1=e_1+O_L(|\xi_i|^L+\|w\|).                                    \tag{3}
\]
The fast row is strictly below one by continuity, since its limiting absolute row sum is \(r(0)\). This proof also gives the local slow gain \(e^{a/2}+(3/2+O(|h|))|\xi|^2+O_L(|\xi|^3+\|w\|)\) as an upper bound. Indeed \(X_0=-\xi+\xi^3/2+O(\xi^5)\). The moving tangent eliminates all mixed linear terms even before passing to the critical limit.

### Proof of the orbit and product estimates

Differentiate the coordinate in [Shift102, 34–39](Shift102.md), here with fixed analytic \(\sigma(h)\), to get
\[
 y_u=\frac{u-\sigma}{u(1+hu)},\qquad
 \dot\xi=-\frac{\xi(1+hu)}{2(u-\sigma)},\qquad
 X'_h(\xi_i)=\frac{\dot\xi_{i+1}}{\dot\xi_i}.
\]
The first identity follows on the real germ and extends on the strip by the fixed-point formula for \(U\). In particular it does not require choosing a global principal logarithm of \(u\). Since \(u=e^{hy}U,\ 1+hu=e^{hy}U^{h\sigma/(1+h\sigma)}\), the bounds of Part I show
\[
 |u|\asymp_\theta\phi/d,\qquad |1+hu|\asymp_\theta 1/d,\qquad
 |\dot\xi|\asymp_\theta d^{1/2}\phi^{-3/2} .                              \tag{4}
\]
On the small full disks the corresponding derivative has size \(\asymp x^{-3/2}\).

Use pointwise sector radii \(E_i=|\dot\xi_i|d_i^{1/2}\phi_i^{-5/2}\asymp_\theta d_i\phi_i^{-4}\), where \(d_i=d(x_i)\), \(\phi_i=\phi(x_i)\). By (3) the weighted norm from radius \(E_{i+1}\) to \(E_i\) is at most
\[
 (1+C_L(|\xi_i|^3+E_{i+1}))e^{-a/2}(1+T(x_i)\phi_a(1))^{-5/2}
 \le1-a/4-T(x_i)
\]
far to the right, with the mesh sufficiently small. Here \(\phi_a(1)=(1-e^{-a})/a\). Indeed \(|\xi_i|^3/T(x_i)=O_\theta(x_i^{-1/2})\) and \(E_{i+1}/T(x_i)=O_\theta(\phi_i^{-3})\), and the two first-order margins are strict. The zero-input term divided by \(E_i T(x_i)\) is \(O_\theta(d_i^{7/2}\phi_i^{-1/2})\). This proves invariance and convergence as in Part I. To identify the solution one may compare directly with the orbit of R 63–74. Its polynomial and the degree-ten polynomial differ by \(O_L(|\xi|^{11})\) since the first ten coefficients agree, and its tube \(d\phi^{-\nu}\), \(\nu\ge20\), is \(o(E)\) as the starting abscissa increases and the admissible mesh decreases. The frame changes stay bounded. Hence the same fixed point belongs to the new tube and uniqueness applies. Alternatively one may perform this comparison on each positive real \(h\) using the right germ and then continue. At \(h=0\) the old critical error \(O(x^{-20})\) and the fixed-polynomial difference put the earlier critical solution in the new tube. The critical normalized gains have product zero. The procedure needs no enclosure for a growing-degree derivative.

For full disks use the radii \(2|\dot\xi_i|x_i^{-5/2}\). The gain is bounded by \((1+O(x_i^{-3/2}))(1+1/x_i)^{-5/2}\le1-1/x_i\). the normalized forcing is \(O(x_i^{-3/2})\). The factor 2 admits the sector orbit on overlap since \(d_i^{1/2}(x_i/\phi_i)^{5/2}<2\) for sufficiently small \(a x_i\). The terminal proposals are inside the tubes by the fixed-prefix difference from R 45. The radii need only be continuous weights for inequalities. Holomorphy comes from the implicit maps on their open neighborhoods.

In either regime \(|\xi_i|^3=O_\theta(x_i^{-3/2})\) and \(\|w\|=O_\theta(x_i^{-4})\). In the sector use boundedness of \(v^4e^{-v}/(1-e^{-v})^4\) for \(v\ge0\). Thus \(\prod_{i<j}\|J_i\|\le1+O_\theta(x^{-1/2})\) by the summable power bound. For the reverse estimate telescope the action on \(e_1\), using
\[
 J_0\cdots J_{j-1}e_1-e_1
   =\sum_{i<j}J_0\cdots J_{i-1}(J_i e_1-e_1).
\]
The norm on the right is \(O_\theta(x^{-1/2})\). Dividing by the exact telescoping derivative ratio proves (1), since \(\phi(x+j)/\phi(x)\le1+j/x\) by concavity. At criticality \(u=y+\sigma(0)\log u\) gives \(|\dot\xi|=(1+O((\log x)/x))/(2x^{3/2})\) uniformly in the bounded strip. In the original terminal series of R 80–92 it now suffices to allocate half a power of the \(T\)-ratio to cancel \(e^{a j/2}\). The remaining exponent is \(2-\gamma\), \(\gamma=(m+1)/2\), and the sum is bounded by \(1+x/(\gamma-3)\) for \(\gamma>3\). This proves the claimed sharp transfer and supplies a shorter terminal argument.

### Physical stationary sensitivity

Write \(Z_i(y)\) for the true pair on the selected character at \(y_i\), viewed on a small spatial disk. All derivatives below hold mesh fixed. Cauchy on a slightly taller strip bounds the spatial derivative of \(Z_i-F_L(\xi_i)\) by \(O_\theta(E_i)\). The weights are comparable on each fixed small disk by (4). Define
\[
 v_i=P_i^{-1}\frac{\partial_y Z_i}{\ell_*(h)\dot\xi_i}
     =e_1+O_\theta(x_i^{-5/2}),\qquad W_i=(v_i,e_2).
\]
Indeed \(E_i/|\dot\xi_i|=d_i^{1/2}\phi_i^{-5/2}\le C x_i^{-5/2}\). Differentiating the original equation gives \(J_i v_{i+1}=v_i\) at the true orbit. Hence
\[
 W_i^{-1}J_iW_{i+1}=
 \begin{pmatrix}1&a_i\\0&b_i\end{pmatrix},\quad
 a_i=O_\theta(x_i^{-3/2}),\quad
 b_i=r\left(\frac{\dot\xi_{i+1}}{\dot\xi_i}\right)^2
                      \frac{\delta_{i+1}}{\delta_i},\qquad
 \delta_i=\det(C(Z_i)P_iW_i).
\]
Here (3) and the shear give the off-diagonal estimate, and the determinant identity \(\det B(Z)=r\det C(Z)\) is [Cycle104, 7–21](Cycle104.md). The \(\delta_i\) and their reciprocals are uniformly bounded. By continuity \(|b_i|\le q_0<1\) throughout a sufficiently distant strip. The product in increasing index order is exactly
\[
 W_0^{-1}J_0\cdots J_{j-1}W_j=
 \begin{pmatrix}1&\tau_j\\0&\Delta_j\end{pmatrix},
 \quad \tau_0=0,\quad
 \tau_{i+1}=a_i+b_i\tau_i,\quad
 \Delta_j=r^j(\dot\xi_j/\dot\xi_0)^2\delta_j/\delta_0.                    \tag{5}
\]
Thus \(\tau_j=O_\theta(x_j^{-3/2})\), by induction with \(q_0(1+1/x_i)^{3/2}<q_1<1\) and a sufficiently large prefactor.

Let \(\mathcal L\) denote the bounded row taking a variation in the seed pair \(Z_0\) to the first variation of the fold after the fixed regular path. In the eliminated stationary system \(F=F_T=0\) the first component gives \(\delta\Omega_*=-\delta F/F_y\), so this row depends only on the value of the input variation at the unperturbed spatial point. There is no dependence on the derivative of the varying input. The spatial coordinate enters the regular steps and the final pair only through the translated data, as in [Constant103, 108–124](Constant103.md). Translating the seed by a scalar \(s\) translates the fold by \(-s\). Equivalently \(\mathcal L\,\partial_y Z_0=-1\). Therefore
\[
 \mathcal L P_0W_0=\left(-\frac{1}{\ell_*\dot\xi_0},\,b_*\right)
\]
for some uniformly bounded \(b_*\), using the fixed seed. Combining this identity with (5) gives the exact row
\[
 \delta\Omega_*=-\frac{1}{\ell_*\dot\xi_j}
   (1,\ \tau_j-\ell_*\dot\xi_0 b_*\Delta_j)\ W_j^{-1} w .               \tag{6}
\]
This proves (2), including the leading sign. The direction \(w=W_j(-\tau_j,1)^t\) has response bounded by \(C_\theta|r|^j |\dot\xi_j/\dot\xi_0|\), by the second entry in (5). At \(h=0\) the \(e_2\) response costs only \(O(1)\). The critical sensitivity refers to an **absolute** perturbation in the stated coordinates. It does not assert a corresponding nonlinear radius of validity independent of the terminal distance.

Finally take an arbitrary fixed integer \(q\ge2\), choose \(L=2q+6\) and eliminate the first-row off-diagonal through degree \(q\). All pivots \(\mu^{-1}(-\mu)^s-r\mu\), \(1\le s\le q\), are nonzero after shrinking the parameter neighborhood for this fixed \(q\). Use \(E=|\dot\xi|d^{1/2}\phi^{-(q+1/2)}\) and the corresponding disk weights \(2|\dot\xi|x^{-(q+1/2)}\). Then \(E\asymp d\phi^{-(q+2)}\), and the free term divided by \(ET\) still gains \(\phi^{-1/2}\). For identification use R with \(\nu>q+2\) and the reference degree there sufficiently large. At zero the resulting solution agrees with the critical one by the lower-degree uniqueness on the degree-ten tube. Equations (3) and (5) now give \(a_i,\tau_i=O_{\theta,q}(x_i^{-(q+1)/2})\), since \(v_i-e_1=O_{\theta,q}(x_i^{-q-1/2})\). At criticality the second-coordinate sensitivity is \(O_q(x_j^{1-q/2})\) by (6). Choose \(q\ge2p+2\). No uniformity in this choice of high degree is claimed.

The formula isolates a single transported row on the physical orbit. An exponentially small transverse response at fixed input normalization by itself gives no lower or upper geometric bound for \(B_n\). The projections of the actual high-order defects onto the surviving row must still be controlled.

## III. Coefficient extraction corollary and its sharp limitation

Use the finite chains from R 109–130 in the **\(\epsilon\) variable**. Write \(c,\lambda>0\) for any admissible constants, so
\[
 \|P_{m+1}-P_m\|_{|\epsilon|\le c/(m+1)}\le C e^{-\lambda m},
 \qquad
 |\mathcal H-P_m|\le C e^{-\lambda m}
 \quad (|\epsilon|\le c/m\text{ in the sector}).
\]
All increments are holomorphic on neighborhoods of their disks, vanish at zero, and the fixed first chain \(P_{m_0}\) is holomorphic on \(|\epsilon|\le c/m_0\). These constants are existential for the physical filter. They must be chosen from the same construction throughout.

**Quantitative extraction.** If \(M\ge m_0,\ \lambda>n/(M+1)\), then
\[
 \boxed{\displaystyle
 |B_n-[\epsilon^n]P_M|
 \le \frac{C e^{-\lambda M} ((M+1)/c)^n}
            {1-\exp(-\lambda+n/(M+1))}.}                                \tag{7}
\]
Indeed the absolute Cauchy bounds for omitted increments have successive ratios at most \(\exp(-\lambda+n/(M+1))\). In particular for any fixed real \(d_0\), the choice
\[
 \frac{\lambda M}{n}=\log n+\log\log n+d_0+o(1)
\]
gives the upper bound \(e^{-d_0}/(\lambda c)\) for the \(n\)-th root of the error. Taking \(d_0=d_0(n)\to\infty\) with \(d_0(n)=o(\log n)\) instead gives zero root limit. This gives the same ordinary radius test as R 125–130 at \(O(n\log n)\) chain length and polynomial degree. It is an asymptotic size estimate. No run time or numerical choice of admissible \(c,\lambda\) follows.

**Gevrey constant and exponential accuracy.** The Borel radius is at least \(\lambda c\). Indeed
\[
 \sum_{m\ge0} e^{-\lambda m}(m+1)^n
    \le e^{2\lambda} n!\lambda^{-n-1}
\]
by integrating \(s^n e^{-\lambda s}\) over each interval \([m+1,m+2]\). The initial term is absorbed by enlarging the coefficient prefactor. More precisely, with \(t=|\epsilon|\) small, one can take
\[
 \left|\mathcal H(\epsilon)-\sum_{n<p} B_n\epsilon^n\right|
    \le C_1(p+1)p! \left(\frac{t}{\lambda c}\right)^p,\qquad B_0=0.     \tag{8}
\]
To see this take \(\eta=p/(p+1)\), \(M=\lfloor\eta c/t\rfloor\), large enough uniformly since \(\eta\ge1/2\). The retained Taylor tails cost a factor \(1/(1-\eta)\) times their degree-\(p\) Cauchy estimates, including the fixed first term. For omitted increments \(z=(m+1)t/c>\eta\) and
\[
 \sum_{j<p}z^j \le (z/\eta)^p \sum_{j<p}\eta^j
 \le e(p+1)z^p .
\]
The same moment bound controls these terms. The sector discrepancy costs at most \(Ce^\lambda e^{-\lambda\eta c/t}\), bounded by \(Ce^{\lambda+1}p!(t/(\lambda c))^p\) since \(\eta^{-p}\le e\). This proves (8). Stirling's estimate at \(p=\lfloor\lambda c/t\rfloor\) gives \(O(t^{-3/2}e^{-\lambda c/t})\). This rate is a consequence of the admissible constants and is not asserted optimal for the physical orbit.

**Sharpness in the class of shrinking-disk estimates.** For \(m\ge1\) let \(z_m=(m+1)\epsilon/c\), \(q_m=m/(m+1)\), and use
\[
 P_1=0,\qquad P_{m+1}-P_m
    = \frac{e^{-\lambda m}}{m+1}\frac{z_m}{1+q_m z_m}.
\]
The pole lies strictly outside each required disk. The disk norm is at most \(e^{-\lambda m}\) by \(1-q_m=1/(m+1)\). On the right half-plane the fraction has modulus at most \(1/q_m\), so the infinite sum has the required sector tail. Every degree \(n\ge1\) has one sign across all increments, with individual coefficient modulus
\[
 e^{-\lambda m}\,m^{n-1}c^{-n}.
\]
At the indicated \(M\) with fixed \(d_0\), the first omitted term has \(n\)-th root tending to \(e^{-d_0}/(\lambda c)\), proving the exact threshold under the two estimates. Taking \(m=\lfloor n/\lambda\rfloor\) and using Stirling shows the Borel radius equals \(\lambda c\). The same sequence and its negative tail beyond \(M\), with equal prescribed prefixes, also obstruct a uniform improvement from the finite prefix alone. This example uses only the two disk and sector estimates. It is separate from the dynamical comparison of Theorem 101 and from the filter itself. Determining ordinary convergence for the physical \(B_n\) still requires further structure.

## IV. Explicit exponential rate for the physical filter

The shrinking-disk argument admits an explicit pair of admissible asymptotic constants for the physical series. On the positive ray and in the closed sector \(|\arg\epsilon|\le\pi/6\) one can use
\[
 \boxed{\quad \lambda=.65,\qquad c=.24,\qquad \lambda c=.156 .\quad}       \tag{9}
\]
In particular the physical Borel radius is at least .156 and the error at \(p=\lfloor .156/|\epsilon|\rfloor\) is \(O(|\epsilon|^{-3/2}e^{-.156/|\epsilon|})\). The prefactor and sufficiently small mesh threshold remain unspecified. The estimate is for the physical regular part after exact logarithmic subtraction. It does not prove summability or ordinary convergence.

### A bootstrap for the growing chart

Let \(P_0(h)\) in this part alone be the equilibrium eigenbasis of \(C(0)^{-1}B(0)\), with a slow kernel column and a fast kernel column as in [Chart102, 52–57](Chart102.md). Write \(F_h\) for the exact **formal** chart in I 111–122, with coefficients \(f_j\). For a sufficiently small fixed \(\delta>0\) put \(d_j=\min(\delta,2/j)\) and define
\[
 a_j=\frac{\sup_{|h|\le d_j}\|P_0(h)^{-1} f_j(h)\|}{\sqrt{j!}},\qquad
 b_j=\frac{\sup_{|h|\le d_j}\|P_0(h)^{-1}[\xi^j]F_h(X_h(\xi))\|}{\sqrt{j!}}.
\]
These \(a_j,b_j\) are local to this argument. The closed disks are allowed by I 132–146 with the following refinement. For \(|h|\le2/j\), \(|z^j|\le e\) and the other pencil root has modulus \(>10\) for \(\delta\) small. The first gap can vanish only at \(h=0\), since \(|(j-1)h/2|<1\). The removability argument already handles that point. On the circle \(|h|=2/j\) for all sufficiently large \(j\) one has
\[
 \left\|P_0^{-1}(C(0)+z^j B(0))^{-1}B(0)P_0\right\|\,|z|^j
 \le 1.75 .                                                            \tag{10}
\]
Indeed the slow entry after taking absolute values is
\(\big|1+(-1)^j e^{(j-1)h/2}\big|^{-1}\).
On \(|v|=1\), both \(|e^v-1|\) and \(|e^v+1|\) exceed \(4/7\). Factoring out \(2e^{v/2}\) reduces this to the lower bounds \(1-\sinh(1/2)\) for \(|\sinh(v/2)|\) and \(2-\cosh(1/2)\) for \(|\cosh(v/2)|\), by the triangle inequality. The smaller resulting lower bound \(2e^{-1/2}(1-\sinh(1/2))\) is above .58. Compactness gives the claim as \(|v|=(j-1)/j\to1\). The second diagonal entry after the same scaling is at most \(e/(10-e)\). The inverses without the factor \(B(0)\) are uniformly bounded as well. Using these inverse estimates in the proof of I 148–170 gives \(\sum a_j t^j<\infty\) for some \(t>0\), allowing the finitely many small \(j\) as initial data.

Here is the improvement:
\[
                      \sum_{j\ge1}(a_j+b_j)(.9)^j<\infty .              \tag{11}
\]
For \(i<j\) write
\[
 \gamma_{j,i}=\sup_{|h|=d_j}
 \left\|P_0^{-1}(C(0)+z^jB(0))^{-1}B(0)P_0\right\|
 \ |[\xi^j]X_h^i|\sqrt{i!/j!},
\]
with the supremum taken over the entire product. These are the off-diagonal linear costs in the degree-\(j\) equation. For any sufficiently large \(j\), Cauchy on \(|\xi|=3/\sqrt j\) gives
\[
 \gamma_{j,i}\le C(\sqrt e/3)^{j-i}.
\]
The constant absorbs \(|X_h/\xi|^i\), uniformly bounded on the circle since \(i\le j,\ |h|\le 2/j\) and \(X_h=z\xi(1+O(\xi^2))\). The factorial inequality of Part I supplies the remaining factor. The same geometric estimate without the inverse applies to all shifted coefficients with \(i\le j\) on the closed disks, by enlarging \(C\) for the finite initial rows. Hence \(\sum_{j\le N} b_j t^j\le C'\sum_{i\le N}a_i t^i\) for \(0<t\le.9\).

Only even gaps contribute. For fixed \(p\ge1\), \(j=i+2p\), expansion of
\[
 (X_h/(z\xi))^i=(1+(-1/2+O(h))\xi^2+O(\xi^4))^i
\]
shows that the degree-\(2p\) coefficient is \(\binom{i}{p}(-1/2+O(h))^p+O_p(i^{p-1})\), since any higher term uses fewer than \(p\) nonconstant factors. Also \(|z|^{i-j}\to1\) uniformly and \(\sqrt{i!/j!}\sim i^{-p}\). By (10), dominated summation in the **columns** gives
\[
 \limsup_{i\to\infty}\sum_{j>i}\gamma_{j,i}t^{j-i}
 \le1.75(e^{t^2/2}-1)<1,\qquad 0<t\le.9.                              \tag{12}
\]

For the nonlinear terms fix such \(t\) and assume (11) with \(t/\sqrt2\) in place of .9. Set \(u_i=(a_i+b_i)t^i\) and \(A_N=\sum_{i=1}^N a_i t^i\). Expanding the analytic vector maps, the total nonlinear contribution to \(A_N\) is bounded above by
\[
 \sum_{\substack{s\ge2,\ i_1,\dots,i_s\ge1\\ j=i_1+\cdots+i_s\le N}}
 K_0 K_1^s \,\frac{\prod_{\ell=1}^s u_{i_\ell}}
              {\sqrt{\binom{j}{i_1,\ldots,i_s}}}.                       \tag{13}
\]
Here \(K_0,K_1\) are independent of \(j,N\), from the inverse bound on the circles, the bounded eigenbasis changes and Cauchy on a common polydisk. All lower-degree coefficient disks contain the current one. Fix an integer \(K\). Tuples with every \(i_\ell<K\) contribute a bounded sum independent of \(N\) for fixed \(K\). Indeed their numerators after restoring the \(\sqrt{i_\ell!}\) are bounded by a fixed exponential in \(j\), the number of compositions is at most \(2^j\), and the denominator retains \(\sqrt{j!}\).

Otherwise designate a largest entry \(k\ge K\). Build the multinomial starting at \(k\) and adjoining the remaining entries one at a time. Each addition of \(i\le k\) to the current total \(m\ge k\) costs the factor
\[
 \binom{m+i}{i}^{-1/2}
 \le \max(2,1+K/i)^{-i/2}=:\eta_{K,i},
\]
since \(\binom{m+i}{i}=\prod_{l=1}^i(1+m/l)\). The quantity \(H_K=\sum u_i\eta_{K,i}\) tends to zero by dominated convergence using the hypothesis at \(t/\sqrt2\). Summing over the position of a largest entry and relaxing all other index constraints bounds this part of (13) by
\[
 K_0(1+C') A_N\sum_{s\ge2} s K_1^s H_K^{s-1}=o_K(1) A_N .
\]
The sum in (12) gives a strict factor below one times \(A_N\) plus a fixed finite contribution for the initial columns. Choose \(K\) to preserve this strict margin. Then \(A_N\) is bounded uniformly in \(N\). This proves the bootstrap step. Finitely many multiplications of the initial radius by \(\sqrt2\), with the last step capped at .9, prove (11). The argument uses the actual slow pencil multiplier and the critical shift coefficient. It does not require numerical values of the individual analytic majorant prefactors.

### Consequences for the defect and physical chain

For all large \(m\), on \(|h|\le2/m,\ |\xi|\le1.4/\sqrt m\), both arguments \(\xi,X_h(\xi)\) are bounded by \(1.41/\sqrt m\), since \(X_h/\xi=z(1+O(\xi^2))\). By (11) and Stirling,
\[
 \|f_k\|\, (1.41/\sqrt m)^k
 \le C k^{1/4}\left(\frac{1.41}{.9\sqrt e}\right)^k(k/m)^{k/2},
 \qquad 1\le k\le m .
\]
The constant inside parentheses is below one. Reserving a factor \(\sqrt{k/m}\) gives an \(O(m^{-1/2})\) bound on the sum. For any fixed prefix degree \(L\), removing \(|\xi|^{L+1}\) from the higher terms likewise leaves a bounded sum on this disk, since \(k\ge L+1\) permits reserving \((k/m)^{(L+1)/2}\). The \(X_h\) argument is handled using its bounded ratio to \(\xi\). Schwarz applied to the residual now proves R 41–43 with \(a_*=1.4,\ \kappa=2\) for all sufficiently large \(m\). The same maximum estimate and Schwarz apply to the single difference \(F_{m+1}-F_m\) on the degree-\(m+1\) disks.

Use \(N_m=4m\), \(|h|\le .249/m\). On the finite path through \(N_m+4\) one has \(x_i |h|\le1\) for all sufficiently large \(m\), uniformly on the fixed seed disk. The coordinate proof extends to this full radius. Indeed \(p_0=(1-e^{-hy})/h\) obeys \(|p_0|\asymp x\) with argument separated from the cut when \(|h|x\le1\), by \(p_0=y\int_0^1 e^{-shy}\,ds\) and \(|\Im(hy)|\le1+O(1/x)\). The same fixed point gives \(U=p_0+O(\log x)\). Thus
\[
 \frac{u}{x}=\frac{e^v-1}{v}+O((1+\log x)/x),\qquad v=h x.
\]
The modulus of the analytic quotient on \(|v|\le1\) is at least \(2 e^{-1/2}(1-\sinh(1/2))>.58\) by the preceding bound and the maximum principle on its reciprocal. In particular \(|\xi|^2\le 2/x\) for sufficiently large \(x\). The formula for \(\dot\xi\) still gives \(|\dot\xi|\asymp x^{-3/2}\). Hence the finite-disk proof in Part II works with this full radius, enlarging the disk tube prefactor from 2 to 4 to include the sector comparison since \(\phi/x\ge1-e^{-1}\) when \(a x\le1\). The character identity holds by continuation on the full disks.

On the infinite sector tail use \(|\arg h|\le\pi/4\). Uniformly on the strip \(|p_0|\ge(1-o(1))\phi/\sqrt2\) as the starting abscissa increases and the mesh decreases. This follows from \(\Re(hy)\ge ax(1-O(1/x))\), concavity of \(1-e^{-v}\) for positive \(v\), and \(a/|h|\ge1/\sqrt2\). Thus \(|\xi|^2\le2T\) there. Both on this tail and on the extra block the ratio in the residual estimate is at most
\[
 \frac{\sqrt{2(m+1)/(4m+O(1))}}{1.4}<.51
\]
for all sufficiently large \(m\). The same bound is valid for the nested polynomial difference at the shared terminal point. By Part II the seed errors are bounded by a fixed polynomial in \(m\) times \(.51^m\). Since \(-\log(.51)>.65\), they are \(O(e^{-.65m})\).

For the stationary transport it is important **not to shrink the asymptotic disk constant by a fixed factor**. Use the telescoping proof of T 209 instead of the \(O(m|h|)\) shortcut in R 107. A sufficiently late fixed index \(m_1\) makes the sum of subsequent differences on the nested disks arbitrarily small and the critical chain at \(m_1\) arbitrarily close to the desired seed. For all sufficiently large \(m\), that fixed chain stays close throughout \(|h|\le .249/m\) by continuity. The sector solution is also close there by the terminal comparison. The fixed stationary solve thus transports the bounds on these same disks. Finally \(|\epsilon|\le .24/m\) implies \(|h|\le .249/m\) for large \(m\), and \(|\arg\epsilon|\le\pi/6\) implies \(|\arg h|\le\pi/4\) near zero. This gives (9). No numerical evaluation of the eventual starting index is implicit in this argument.


