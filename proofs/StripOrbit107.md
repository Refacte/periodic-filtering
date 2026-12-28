# A horizontal Borel strip for the fully centered physical orbit

The coordinate of the fold is used in every entry of the delayed pair. This centering is essential to the boundary condition at the first point. The proof gives continuation for each fixed orbit entry, with a uniform weighted estimate over the whole orbit. It does not require ordinary convergence of the fold series.

## 1. Statement and inputs

Use the coordinates of [Regular105](Regular105.md), [Ray106](Ray106.md) and [Regular-review106](Regular-review106.md). Write \(a=-\log r=4\alpha_0>0\) at criticality, \(x=1+k\), and write \(\Omega(\epsilon)\) for the full formal exact-gauge fold position with constant \(\omega\). Set
\[
 S_k(\epsilon)=D^{[k]}(\epsilon,\Omega(\epsilon)),\qquad
 S_{j,k}=[\epsilon^j]S_k,\qquad
 U_k(t)=\mathcal B S_k(t)=\sum_{j\ge1}S_{j,k}\frac{t^{j-1}}{(j-1)!}.
\]
The pair consists of width excess and center at position \(\Omega+x\) with alternating character.

**Claim.** Each \(U_k\) has a single-valued holomorphic continuation to
\[
                              |\Im t|<2\pi a .
\]
More precisely, fix a unit complex number \(\nu\), \(T>0\) and a real \(\theta\) such that
\[
             \frac{|\Im\nu|}{2\pi}<\theta<\frac aT .
\]
For a sufficiently narrow open angular interval about \(\nu\) and \(0<|t|\le T\) in that interval, there is a uniform bound
\[
 \|U_k(t)\|\le C |t|^{-1/2}\exp(x\ell(t)),\qquad
 \ell(t)=\theta\Re(\bar\nu t).                                      \tag{1}
\]
Constants depend on the ray, the length and the strict margins. They need not work on the entire positive ray at once. This gives a Borel radius of at least \(2\pi a\) also for the exponential Borel transform with denominator \(j!\), by one integration. It gives no upper radius, no exponential type at infinity and no Laplace reconstruction statement.

The input estimates used here precede this strip argument.

* The exact-gauge \(\Omega\) has coefficients bounded by \(C^j j!\) for \(j\ge1\). This follows from Theorem 100 and the analytic terms in its gauge identity, dividing by the simple factor \(h\) and increasing \(C\). No particular numerical Gevrey constant is needed.
* [Regular105](Regular105.md), Parts 2–5, supplies finite charts on shrinking disks, small defects and the regular transport to the collar. We use the original small constants there. Part 2 below spells out the uniformity in \(k\) and a directional extension of the direct terminal proposal only.
* At the critical solution use \(t_k=\partial_yD^{[k]}(0,\omega)\), \(P_k=-C_k^{-1}E_{k+1}\) and the stationary row \(\Lambda\) of [Ray106](Ray106.md), Part 2. In particular
\[
 t_k=P_kt_{k+1},\quad \det P_k=r\det C_{k+1}/\det C_k,\quad
 \Lambda t_0=1/2,\qquad \|t_k\|\asymp x^{-3/2}.
\]
The last comparison follows by differentiating the fixed critical chart on a fixed smaller spatial disk. The leading coefficient vector is nonzero, \(|\dot\xi|\sim 1/(2x^{3/2})\), the higher monomials contribute \(O(x^{-2})\), and the solution error is \(O(x^{-4})\) with derivative of that order by Cauchy. The finitely many remaining points are nonzero by the transport equation and the row normalization. All \(C_k,P_k\) and their inverses are uniformly bounded.

## 2. Starting with a very short wedge

We need that the growth in \(k\) can depend on direction even when the available coefficient bounds use a circular disk. A disk estimate alone would give a barrier at \(|t|=2\pi a\) on every ray.

**Uniform coarse estimate.** For all \(j\ge1\),
\[
                     \|S_{j,k}\|\le [C(j+x)]^j .                      \tag{2}
\]
Here is a verification that does not presume convergence of \(\Omega\). For the coefficient of order \(j\) use the polynomial \(\Omega_{\le j}\). On \(|\epsilon|\le c/(m+x+j)\) it differs from \(\omega\) by \(O(|\epsilon|)\) if \(c\) is small, by the factorial bound and the consecutive term ratio for its majorant. As in Part 3 of [Ray106](Ray106.md), place the degree-\(m\) proposal another \(A_0m\) steps beyond \(x\), with \(A_0\) fixed large and even. Denote the resulting pair transported back to \(x\) by \(G_{m,k}\), with the polynomial spatial argument understood. For \(m\ge m_0\) large the starting approximant at \(m_0\) is bounded uniformly and
\[
 \sup_{|\epsilon|\le c/(m+x+j)}\|G_{m+1,k}-G_{m,k}\|
                  \le C e^{-\lambda m}.                              \tag{3}
\]
We can decrease \(c,\lambda>0\) throughout. Indeed on these disks \(|h|(x+A_0(m+1)+O(1))\) is small, and \(|\xi|^2\le C/(x+i)\) at step \(i\) into the orbit. At the far block the ratio in the degree-\(m\) defect is bounded by \(C/\sqrt{A_0}<1/2\). The adjacent charts agree on all retained degrees. The product of step bounds \(1+C/(x+i)\) costs at most a fixed polynomial in \(m\), uniformly in the starting \(x\), and the fixed-degree tubes keep both continuations in those bounds. Finitely many initial steps use fixed analytic inverses. All of this holds on a small fixed spatial disk before substituting the polynomial. At each fixed \(j,k\) the coefficients converge to the selected ones by the sectorial terminal comparison, or equivalently by coefficientwise substitution into the uniform spatial-disk limits of Part 5 of [Regular105](Regular105.md). Cauchy now gives a bound by a fixed exponential in \(j\) times
\[
 (m_0+x+j)^j+\sum_{m\ge m_0} e^{-\lambda m}(m+x+j)^j.
\]
Splitting powers and using \(\sup_{v\ge0}v^j e^{-\lambda v/2}=(2j/(\lambda \mathrm e))^j\) proves (2).

**Directional proposal.** Choose \( |\Im\nu|/(2\pi)<\theta_0<\theta_1<\theta\). In the variable \(v=x\epsilon\) the locus \(\Re(\nu/v)\ge\theta_0\) together with zero is the closed disk of center \(\nu/(2\theta_0)\) and radius \(1/(2\theta_0)\). Take its union with a small closed disk about zero of radius below \(2\pi\). This compact set \(K\) is star-shaped about zero. It avoids the nonzero \(2\pi i\mathbb Z\), since there \(\Re(\nu/v)\le |\Im\nu|/(2\pi)\). It has a slightly larger simply connected neighborhood still avoiding these points. The piecewise circular positive boundary \(\Gamma\) stays away from zero and satisfies \(\Re(\nu/v)\le\theta_0\). On a sufficiently narrow wedge of \(t\)'s this gives
\[
             \Re(t/v)\le\theta_1 |t|,\qquad
             \ell(t)\ge(\theta_1+\gamma)|t|\quad(v\in\Gamma)           \tag{4}
\]
for some \(\gamma>0\).

Fix small \(\alpha>0\), then small \(c_*>0\) and set \(m=\lfloor\alpha x\rfloor\), \(N=\lfloor c_* x\rfloor\) for large \(x\). The single direct chart
\[
 A_k(\epsilon)=F_m\big(\xi(h,x+\Omega_{\le N}(\epsilon))\big)
\]
uses the appropriate sign and \(h\)-dependent chart coefficients. It is analytic for \(x\epsilon\) near \(K\), with \(\|A_k\|\le C x^{-1/2}\). Indeed \(\Omega_{\le N}-\omega=O(1/x)\) by taking \(c_*\) small compared with \(1/\sup_K |v|\) and the Gevrey constant. Write \(u=\xi^{-2}\), \(y=x+\Omega_{\le N}\). The exact coordinate equation is
\[
 u=\frac{\exp\{h(y+\sigma(h)\log u)/(1+h\sigma(h))\}-1}{h}.
\]
Since \(hx=v+O(1/x)\), the equation divided by \(x\) is a contraction in \(u/x\) near \(g(v)=(e^v-1)/v\) with error \(O((1+\log x)/x)\) at \(g(v)\) and derivative \(O(1/x)\). Use the analytic logarithm of \(g(v)\) normalized at zero on the indicated neighborhood, and the local logarithm of \((u/x)/g(v)\) near one. This branch choice is necessary for large directional domains. The fixed point gives \(|\xi|\le C x^{-1/2}\), with the sign obtained by continuation. On a slightly smaller neighborhood choose \(\alpha\) so that \(m|h|\) and \(\sqrt m|\xi|\) are sufficiently small for the chart bounds. The series majorant starts at \(O(x^{-1/2})\) and decreases geometrically through degree \(m\).

**The cost of using only this proposal.** On the smaller circular disks of (3), using \(j=N\) and \(m=\lfloor\alpha x\rfloor\), the direct proposal differs from \(G_{m,k}\) by \(O(e^{-\lambda' m})\). At every intermediate step the degree-\(m\) defect ratio is bounded by \(C\sqrt{\alpha}<1/2\), since the real spatial distance starts at \(x\). All direct proposals and the transported solution lie in the fixed-degree tubes there by the high-degree tail estimate and invariance. Summing the transported defects costs at most a polynomial. The large directional domain was used for evaluating \(A_k\) alone. The common transport comparison uses only small circular disks. By Cauchy, (3) and this comparison, for \(1\le j\le N\),
\[
 x^{-j}\|S_{j,k}-[\epsilon^j]A_k\|
 \le C\sum_{l\ge\lfloor\alpha x\rfloor}e^{-\lambda' l}
                 [C_0(1+l/x)]^j
 \le C e^{-\tau x}                                                   \tag{5}
\]
with some \(\tau>0\). For the last inequality take \(c_*\) small enough that \(c_*<\lambda'/2\) and \(c_*\log(\max(C_0,1))<\lambda'\alpha/4\). In particular the coefficient argument \(\Omega_{\le N}\) is the same throughout (5).

**Borel estimate.** The transform of \(A_k\) is given exactly by
\[
 \mathcal B A_k(t)=\frac{x}{2\pi i}
       \oint_\Gamma A_k(v/x)\frac{e^{xt/v}}{v^2}\,dv .
\]
It costs at most \(C\sqrt x\,e^{\theta_1 |t|x}\) by (4). After multiplication by \(e^{-x\ell(t)}\) this is \(O(|t|^{-1/2})\). The low-degree errors from (5) cost \(C x e^{-\tau x+x|t|}\) before weighting. For \(j>N\), both \(\|S_{j,k}\|\) and \(\|[\epsilon^j]A_k\|\) are at most \((C_1 j)^j\), by (2), Cauchy on a fixed small \(v\)-circle and \(x<j/c_*\). Their transformed tails are bounded uniformly on a sufficiently small disk in \(t\). The finitely many small \(x\)'s enter by (2). Consequently (1) holds on a short wedge \(0<|t|<s_0\) by taking \(s_0\) sufficiently small. This proof handles the one-half power lost in using the derivative Borel transform.

## 3. The linear inverse with an exponential spatial weight

For data \(f_k\) and a scalar \(g\), solve
\[
 w_k-P_k w_{k+1}=f_k,\qquad \Lambda w_0=g .                            \tag{6}
\]
Use \(\|w\|_\beta=\sup_{k\ge0}e^{-\beta x}\|w_k\|\). On every compact subinterval of \(0<\beta<a\), the solution in this space is unique and
\[
                    \|w\|_\beta\le C(\|f\|_\beta+|g|).
\]
To see this, write \(u_k=\det C_k\det(t_k,w_k)\). Then
\[
 u_k=\sum_{j\ge0}r^j\det C_{k+j}\det(t_{k+j}, f_{k+j}),
 \qquad |u_k|\le C x^{-3/2} e^{\beta x}\|f\|_\beta .
\]
Indeed the determinant propagation factor is exactly \(r\), and the terminal term tends to zero since \(r e^\beta<1\). Choose the component \(z_k\) perpendicular to the real vector \(t_k\) with \(\det C_k\det(t_k,z_k)=u_k\), using complex-linear extension. Then \(\|z_k\|\le C e^{\beta x}\|f\|_\beta\). The vector \(f_k-z_k+P_kz_{k+1}\) is parallel to \(t_k\). Writing \(w_k=z_k+b_k t_k\), the row in (6) fixes \(b_0\), and
\[
 |b_{k+1}-b_k|\le C x^{3/2}e^{\beta x}\|f\|_\beta .
\]
Summation forward costs a fixed multiple of \(x^{3/2}e^{\beta x}\) by the positive lower bound on \(\beta\). This proves the assertion. Denote the inverse by \(J\). Its formula is independent of \(\beta\), and for componentwise holomorphic data with locally uniform bounds at \(\beta=\ell(t)\) in such a compact subinterval it preserves componentwise holomorphy. The determinant sum converges normally by the strict upper gap, and the remaining sums at fixed \(k\) are finite.

## 4. The Borel equation

Write \(Z_k=S_k-S_k(0)\). The analytic regular steps and stationary condition described in [Ray106](Ray106.md), Part 2, give
\[
 Z_k-P_k Z_{k+1}=f_k(\epsilon,Z_{k+1}),\qquad
 \Lambda Z_0=g(\epsilon,Z_0).
\]
Each right side has only its direct linear mesh term and Taylor terms of total degree at least two. In the scalar row we divide by \(2 f_y\) and move all other terms to the right. All Taylor forms of degree \(p\) are bounded by \(C_0 C_1^p\) uniformly in \(k\), by common polydisks and finite dimension. The formal orbit satisfies these equations coefficientwise. The terms of order \(n\) in the full composition include \(t_k\Omega_n\). Omitting that term would change the boundary equation.

Use \(W_k(t)=(1,U_k(t))\), the first slot coming from \(\mathcal B\epsilon=1\). For the regular equation use \(W_{k+1}\), and for the scalar equation use \(W_0\). In each nonlinear term of degree \(p\) with multilinear form \(H_p\), the transformed right side is
\[
 t^{p-1}\int_{\substack{s_i\ge0\\\sum s_i=1}}
      H_p(W(s_1t),\ldots,W(s_pt))\,ds_1\cdots ds_{p-1}.                \tag{7}
\]
The linear mesh contributes a constant. Formula (7) follows by multiplying monomials and integrating their powers on the simplex. The series is a local identity for every \(k\) and then on the initial wedge by holomorphy. The unknown \(U\) on the left has exactly the operator of (6).

For later use, if each slot is bounded by \(M |t|^{-1/2}e^{x\ell(t)}\) on the relevant arguments, a term (7) after weighting costs at most
\[
 C_2(C_3 M)^p |t|^{p/2-1}\,
              \frac{\Gamma(1/2)^p}{\Gamma(p/2)} .                    \tag{8}
\]
The integral of \(\prod s_i^{-1/2}\) is the displayed ratio, by successive beta integrals. The weights multiply exactly because \(\ell\) is real linear. The shift to \(x+1\) costs only \(e^{\ell(t)}\), bounded for the whole finite target length. The scalar boundary uses \(x=1\) in its inputs and costs the same single factor. The estimate also bounds integration over a fixed subregion of the simplex. It supplies locally uniform convergence and holomorphy by integrable domination at the faces. In particular applying \(J\) pointwise on the initial wedge gives the original \(U\), by uniqueness for every \(0<\ell(t)<a\).

## 5. Extension across one radial endpoint

Choose a slightly larger target length \(T'>T\) with \(\theta T'<a\). Shrink the initial wedge once to a convex open wedge with \(\ell(t)\ge \theta |t|/2\). Suppose the solution is known there up to radius \(R\ge s_0/2\), with (1) and the Borel equation, allowing the opening to decrease from step to step. We give a uniform positive extension length. The bound \(C\) on the known part can grow from one step to the next. It will not determine the length.

Take \(0<d<s_0/32\), small enough also that \(T+3d<T'\), and let \(q=1-2d/R\). Then \(q>1/2\), \(q(R+d)<R\), and \((1-q)(R+d)<3d\). We need the step only for \(R\le T\). In (7) split at the fixed fractions \(s_i=q\). On the region \(\max_i s_i\le q\) the entire integrand is known for \(|t|<R+d\). There can be at most one slot with \(s_i>q\), and on that region all other slots use the original short-wedge data at distances less than \(3d\). Integrating those \(p-1\) slots first gives a sum of terms
\[
                       \int_{qt}^{t} K(t-s) W(s)\,ds .                  \tag{9}
\]
Here \(K\) is a linear map into the regular or scalar row using the correct input site, with the sum over positions of the singled-out slot understood. It is built only from initial data. For \(0<|v|<3d\), its sitewise operator bound is
\[
                \|K(v)\|\le C_4 |v|^{-1/2}e^{x_{\rm in}\ell(v)},         \tag{10}
\]
where \(x_{\rm in}=x+1\) for the regular row, \(1\) for the boundary. In fact use (8) with \(p-1\) slots before site weighting, multiply by at most \(p C_0 C_1^p\) for the forms and possible choices, then sum. The worst power at zero is \(-1/2\) at \(p=2\). The constant \(C_4\) can be fixed using the initial wedge up to \(s_0/2\) independently of \(R,d\), and all later bounds. The kernel is holomorphic at every interior nonzero point of the short wedge.

**Preserving holomorphy.** Put \(t_*=(R-d)\nu\) and use the patch
\[
              t=t_*+w,\qquad 0<|w|<2d,\quad w\ \text{in the wedge}.
\]
It lies in the same angular interval with \(|t|<R+d\), and \(\ell(t)\) lies in a compact subinterval of \((0,a)\) depending only on the initial and target lengths and \(\theta\). Replace (9) by the sum of integrals on \([qt,t_*]\) and \([t_*,t]\). Along the first segment the arguments \(s\) lie in the known wedge of radius \(R\), and \(t-s\) lies in the short wedge of radius \(3d\) because its endpoints are \((1-q)t\) and \(w\). Along the second segment except for endpoints the arguments \(s\) belong to the patch and \(t-s\) to the short wedge. Convexity and the linear weight are essential to both assertions. On the overlap with the old solution the contour deformation is legitimate since the triangle stays in these domains, with at most an integrable endpoint singularity at \(s=t\) by (10). Equivalently it suffices to check equality on the central radial segment, where the split is an ordinary interval decomposition with orientation.

The known first segment is uniformly bounded after weighting. Indeed, with \(s\) parametrized from \(qt\) to \(t_*\) by \(0\le u\le1\), the modulus of \(t-s\) is at least \((1-u)(1-q)|t|/2\) by projection on \(\nu\). The length of the segment is at most \(5d\). Both the known terms and the integrals along the second segment are componentwise holomorphic on the patch for componentwise holomorphic inputs, by parametrization of the segments and integrable domination. The endpoint at \(t_*\) has measure zero and needs no separate value of the unknown.

**Contraction and agreement.** Apply \(J\) to the resulting right sides. Work in the complete space of componentwise holomorphic pairs indexed by \(k\) on the patch with finite norm
\[
               \sup_{k,t} e^{-x\ell(t)}\|U_k(t)\|.
\]
Only the second segment involves unknowns, linearly. The weighted Lipschitz constant is at most
\[
             C_5\int_0^{2d} v^{-1/2}\,dv=2 C_5\sqrt{2d}.               \tag{11}
\]
The constant uses (10), the single input-site shift factor at most \(e^{\theta T'}\), and the uniform linear inverse on the compact interval. It is independent of the amplitude of the known long-wedge solution and of the angular width. The affine inhomogeneity is bounded by (8), (10) and the first-segment estimate, possibly with a large finite norm. Choose \(d\) once so that (11) is below \(1/2\). Iteration converges in the indicated space. Formula (6) holds for this construction with exactly the chosen right sides.

On the radial segment \(t=t_*+v\nu\), \(0<v<d\), the known and new functions solve the same equation with the same known sources. The same estimate (11) restricted to this segment forces equality there. The overlap is connected by convexity, so componentwise holomorphic uniqueness glues the functions. To return to the original radial integral equation, restrict to a narrower wedge with radius \(R+d/2\) contained in the union. Such a wedge exists since the entire compact radial interval \([R,R+d/2]\nu\) is interior to the patch. The bound (1) persists with a new finite constant. The radial right sides (7) are holomorphic there by (8). Their equality to the left sides follows by the identity principle from the original short wedge. This last step avoids any assumption of an analytic dependence on a cutoff defined by \(|t|\).

Only finitely many steps are needed. If a step would end exactly at the target, take one more small step so that the target is interior. The openings can decrease and remain positive after finitely many restrictions. The patchwise continuations for all rays agree on overlapping wedges by the original common germ and connected radial overlaps. They also agree with the initial disk from (2). Wedges can always be chosen to lie inside the target strip by its strict margin. The union gives single-valued holomorphic continuation throughout \(|\Im t|<2\pi a\), as claimed.

## 6. What the strip leaves open

No lower bound on a singularity at the boundary has been used. The proof only needs the determinant contraction in the fast direction, the full stationary boundary condition fixing the slow component, and the directional proposal in the far orbit. The inverse estimate degenerates as the upper spatial weight approaches \(a\). The wedge width and growth constant may degenerate as the radial length tends to infinity.

The \(S_k\) are the orbit **after** full formal translation by \(\Omega\). The linear homogeneous direction \(t_k\) represents spatial translation. Fixing it with the stationary equation removes the unknown displacement from the equations for the centered orbit. Consequently this result alone gives neither a horizontal strip for the displacement nor an answer about ordinary convergence of the physical \(B_n\). A separate normalization-at-infinity argument would be needed to recover that translation.
