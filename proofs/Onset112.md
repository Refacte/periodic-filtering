# Two-slit transfer and an effective upper bound for alternation

The notation here is local to this note. The proof audits Sections 539–540 of edition 111. Parts 1–4 give a bound by finite data. Parts 5–7 explain how to get the apparently global datum on the rest of the circle by a terminating construction. The construction is intended as a proof of effectivity. Part 8 gives a symbolic integer cutoff on combining the local and rim estimates. Its decimal expansion has not been evaluated.

## 1. Audit of the jump integral

Fix \(a=\pm A,\ A=2\pi^2\), \(z=\pm p+i\sqrt{1-p^2}\) with matching signs, and \(f(x)=B_\epsilon(Ax)\). On the inward direction for \(\zeta=(a-t)/z\) one has \(\Re\zeta>0\) in both cases. The intersection with the reflected condition contains a wedge around the inward radius. The upper right radial side is inward and the upper left radial side is outward, hence the prefactor of the upper integral in the \(y\) variable is \(-1/(2\pi i)\) at \(A\) and \(+1/(2\pi i)\) at \(-A\). Use the conjugate expression at \(\bar t\), then conjugate the output. The sign change from conjugating \(1/i\) is necessary.

In Section 539 the analytic multiplier is
\[
 U(t,h)=\frac{h^2 e^{-h}}{(1-e^{-h})^2}
          \exp\!\left[t\left(\frac1{1-e^{-h}}-\frac1h\right)\right].
\]
For \(|h|\le1/4, |t|\le2A\), \(H=e^{70}\) bounds both it and its \(t\) derivative. Indeed \(|1-e^{-h}-h|\le e^{1/4}|h|^2/2\) gives \(|1-e^{-h}|\ge |h|/2\) and the exponent quotient is bounded by \(e^{1/4}\). The value at zero is \(e^{t/2}\). A bound on this multiplier alone does not enclose the normalized jump.

Use the following data from the proof of the sectorial comparisons, possibly separate on the two rays.

* The parameter contour uses \(m/c\le y\le(m+1)/c\). Choose \(m_0\) with \(Y_0=m_0/c\ge4\). On the initial circle let \(B\) bound the modulus of the piecewise scalar. On the complementary short arc at radius \(c/(m+1)\) use \(|P_{m+1}-P_m|\le D e^{-\rho m}\) with \(\rho c>2Ap\), for \(m\ge m_0\). Only a crude isotropic bound is needed at this small \(p\).
* For all \(y\ge Y_0\) the normalized jump of Theorem 134 differs from \(C_{\lfloor ry\rfloor}(z/y)\) by at most \(D_e e^{-\mu y}\), \(\mu>0\). Take \(n_0=\lfloor rY_0\rfloor\ge1\), beyond the starting cutoff for these approximants. Each \(C_j\) is holomorphic on a slightly enlarged disk \(|h|\le b_0/j\), \(r<b_0<b,\ b_0/n_0\le1/4\). Use \(|C_{n_0}|\le D_0\), \(|C_j-C_{j-1}|\le D_1 e^{-\nu j}\) on those disks for \(j>n_0\), \(\nu>0\). A change from exponent \(j-1\) to \(j\) costs \(e^\nu\) in the constant.
* Choose a common positive rational \(d\le1/8\) such that, with \(\tau=2Ad\),
\[
 \tau<\min(\mu/2,\ \nu r/6,\ 1/(3Y_0),\ c\rho/2-Ap).
\]
All tests are strict so a dyadic search suffices. The constants for the two signs can be different.

This formulation fixes the first term in the telescoping sum of Section 539. Increments \(g_j(v,t)\) are \(U(t,zv)\) times \(C_{n_0}(zv)\) for the first term, then times \(C_j(zv)-C_{j-1}(zv)\). With \(D_j^*=D_0\) initially and \(D_j^*=D_1e^{-\nu j}\) thereafter, Cauchy gives
\[
   |[v^k]g_j|,\quad |[v^k]\partial_tg_j|\le H D_j^*(j/b_0)^k .
\]
This also gives a direct holomorphic bound on the eventual logarithmic multiplier even for very small relative rates \(\mu\).

The \(j\)-integral starts at \(Y_{n_0}=Y_0\) and \(Y_j=j/r\) for \(j>n_0\). Endpoints of the intervals are of measure zero. For \(\Re\zeta>0\) the interchange of the integral and both sums is absolutely justified by \(j/(b_0 Y_j)\le r/b_0<1\), summability of \(D_j^*\) and integrability of \(e^{-\Re\zeta\, y}/y\) away from zero. The exact integral of \(y^{-k-1}\) against the exponential is \(Y_j^{-k} E_{k+1}(\zeta Y_j)\).

## 2. Entire terms, branch constants and quantitative multipliers

Integration by parts gives \(k E_{k+1}=e^{-x}-x E_k\) for \(k\ge1\). Thus
\[
 E_{k+1}(x)=\frac{(-x)^k}{k!}E_1(x)
  + e^{-x}\sum_{\ell=0}^{k-1}(-x)^\ell (k-1-\ell)!/k! .
\]
The sum is empty at \(k=0\). Its coefficients are bounded by \(1/\ell!\). The entire extension of \(E_1(x)+\log x\) has derivative \((1-e^{-x})/x\) and its value at zero has modulus at most two by integrating that derivative from one and bounding \(E_1(1)\le1\). Consequently its modulus is at most \(2+e^{|x|}\). Write
\[
 \log(\zeta Y_j)=\log(1-t/a)+\log(a/z)+\log Y_j.
\]
Use the branch on the inward radius, where \(a/z\) has strictly positive real part. In particular \(|\log(a/z)|<7\). For \(x=\zeta Y_j\) the two analytic coefficients in this split of \(E_{k+1}\) have modulus at most
\((15+\log Y_j)e^{3|\zeta|Y_j}\).
These estimates bound the recurrence on the actual arguments used. The kernel split extends the original inward expression to the chosen slit by the identity theorem.

Here are explicit upper bounds on \(|t-a|\le\tau\). Write
\[
 S_0(s)=\frac1{1-e^{-s}},\qquad S_1(s)=\frac{e^{-s}}{(1-e^{-s})^2}.
\]
Use a common bound \(J_a^*\) for the analytic part \(J_a(t)\) in Theorem 135,
\[
\begin{split}
 J_a^*={}& H B Y_0 e^{2A Y_0}
   +\frac{HD}{c}\{2 S_0(\rho/2)+S_1(\rho/2)\}
   +\frac{2H D_e}{\mu}\\
 &+\frac{H}{1-r/b_0}
     \left[eD_0(15+\log Y_0)+D_1\{15 S_0(\nu/2)+S_1(\nu/2)/r\}\right].
\end{split}
\]
The first term accounts for the whole initial circle. For the short arcs use \(\Re(t/h)\le(Ap+\tau)(m+1)/c\) and their length at most the circumference. Sum from \(m=1\), using \(-\rho m+(\rho/2)(m+1)=-(\rho/2)(m-1)\). Then use the radial integral of the exponentially small error, whose integrand is holomorphic in \(t\) after factoring out the jump. The two radial prefactors together cost at most one. Finally use the moment estimate above, bounding \(\log(j/r)\le j/r\), and use the geometric series in \(k\). This reasoning keeps the sharp angular hypotheses of the earlier jump lemma out of the quantitative bound.

For the log multiplier itself, cancellation of \(Y_j^{-k}Y_j^k\) gives the exact analytic series on each ray before the orientation prefactor,
\[
      -\sum_{j\ge n_0}\sum_{k\ge0}
       ([v^k]g_j(v,t))\,(-\zeta)^k/k! .
\]
In particular the value at \(a\) telescopes the zero-degree increments. Pairing the rays yields precisely the stated \(-K,L\), independently of the Taylor estimates in Section 534. The following bounds are valid for \(\Lambda_a\) and its normalized derivative \(A\Lambda_a'\) respectively,
\[
\begin{split}
 Q_a&=H\left[eD_0+D_1 S_0(\nu/2)\right],\\
 P_a&=AH\left[eD_0(1+n_0/b_0)+D_1\{S_0(\nu/2)+S_1(\nu/2)/b_0\}\right].
\end{split}
\]
Indeed \(|\zeta|\le\tau\), \(|\partial_t\zeta|=1\) and \(e^{\tau j/b_0}\le e^{\nu j/2}\) for subsequent terms. At the initial cutoff the exponent is below one. This derivative bound avoids a spurious amplification by \(1/d\) when the relative rate is small. Alternatively the weaker \(P_a=Q_a/d\) suffices on \(|t-a|\le Ad\) by Cauchy.

## 3. The circle and the two slit jumps

Set \(\Delta=d^2/8,\ R=1+\Delta\). On \(|x|\le R\), outside the two open disks of radius \(d\) centered at \(\pm1\),
\[
 |\Re x|\le (R^2+1-d^2)/2\le1-d^2/4,\qquad |\Im x|\le R<11/10.
\]
Thus this whole set lies in the open rectangle of Theorem 129. Each of the endpoint disks intersects that rectangle in a convex open region containing the inward radius locally. The corresponding outward slit is outside this intersection. This proves the gluing used in Section 540. Let \(M_c\) bound \(|f|\) on the part of \(|x|=R\) in this compact remainder. Parts 5–6 below supply such a bound.

Set \(W=6+\log(1/\Delta)\). Either logarithm on the outer circle has modulus at most \(W\), including both lips. The subtracted function
\[
 g(x)=f(x)+K\log(1-x)-L\log(1+x)
\]
therefore has outer bound
\[
 M=\max\left(M_c,\ \max_{a=\pm A}(J_a^*+WQ_a)\right)+W(K+L).
\]
At the slit from \(a/A\), the jump of \(g\) at normalized distance \(0<u<\Delta\) divided by \(2\pi\) has modulus at most \(P_a u\). This follows by integrating the multiplier derivative on the real segment. The other logarithm and the analytic terms have no jump. Closing circles at the endpoints vanish for each fixed Taylor order, since the remainder is locally bounded there. The outer arcs have total length \(2\pi R\). Thus, for \(k\ge2\),
\[
 \left|[x^k]f-\frac{K-(-1)^k L}{k}\right|
 \le M R^{-k}+\frac{P}{k(k-1)},\qquad P=P_A+P_{-A}.
\]
The last fraction uses the exact integral of \(u(1+u)^{-k-1}\) on the positive real axis. This verifies the sign and the factor \(k\) in Section 540. The higher-order version there follows identically on replacing \(u\) by \(u^J\), using the beta integral for \(k>J\) and \(J\) backward differences of \(-1/k\), with the \((-1)^k\) from the negative endpoint unchanged.

## 4. Integer threshold

Take any rational \(0<G<L-K\), for instance \(4503000000\) using the previous enclosures. Choose any integer \(k_0\ge2\) strictly larger than
\[
 1+4P/G,\qquad
 \frac4{\Delta}\max\{0,\log(16\max(1,M)/(\Delta G))\}.
\]
Then \(P/(k-1)<G/4\) and \(kMR^{-k}<G/4\) for every \(k\ge k_0\). Indeed \(\log R\ge\Delta/2\) and \(k e^{-k\Delta/4}\le4/\Delta\). It follows that \((-1)^n B_n>0\) for all \(n\ge k_0+1\). The constants for the outer contour enter only under the logarithm. A simpler algebraic cutoff follows from
\[
       k R^{-k}\le 2/(\Delta^2(k-1)),
\]
by retaining only term two of the binomial expansion. Either construction uses strict rational upper bounds and never has to decide whether a computable real is an integer.

Knowledge merely of the disk radius and two leading amplitudes cannot yield this result quantitatively. Adding an arbitrary polynomial supported at a single order can reverse that order while retaining the local jump multipliers and any prescribed smaller finite prefix. The outer bound or equivalent finite control of the analytic remainder is essential.

## 5. Uniform off-axis bound at a fixed height

Here is an explicit choice for the analytic arc in Part 3. In this section only, to avoid collisions with the various radii, write
\[
 \mathcal P=2^{2^{10^8}},\quad R_s=\mathcal P^{10000},\quad
 S=R_s^3,\quad \mathcal M=2^{S^{10}},\quad Y=\mathcal M^{100}.
\]
The following local inputs suffice.

* The germs \(\sigma,G,J,\mathcal Z\) of Chart110 and Trees110 are holomorphic on polydisks of coordinate radius at least \(1/\mathcal P\), with modulus at most \(\mathcal P\) in the maximum norm, and \(J(0,0,d,b)=0\) there. We retain the determinant gauge and \(r_0=e^{-4\alpha_0}\) with \(4\alpha_0>3.8\).
* On the chosen seed disk in the spatial variable \(Y_s\), contained in \(|Y_s-S|\le S/10\), regular continuation and the simultaneous fold give a holomorphic map from the mesh and the seed data to the physical scalar, Lipschitz at most \(\mathcal M\) on a ball of radius \(1/\mathcal M\) about the critical data in uniform norm. The scalar at the critical data is zero. It suffices also to have the scalar bounded by \(\mathcal M\) there and Lipschitz at most \(\mathcal M\) in the seed data for fixed mesh. Use the same seed throughout a direction. The orientation of the seed characters is fixed as in the critical selection.

Set \(d=2^{-160}\), \(e=d^2/4=2^{-322}\), \(R=1+e/2\). Here \(e\) denotes a small number, with exponentials written as \(\exp\). We prove
\[
  \sup_{\substack{|x|=R\\|x-1|,|x+1|\ge d}}
  |B_\epsilon(Ax)| < \exp(\mathcal M^5)<\exp(Y^2).
\]
This bound requires no data concerning the singular logarithms. It uses the qualitative selection of the critical seed in Theorem 129, including the physical asymptotic expansion, only to identify an otherwise explicitly majorized sum.

### 5.1. Mesh domain independent of the distance along the arc

Take \(\xi=x/R,\ \gamma=11/10\). The projection constant \(q=\max(|\Re\xi|,|\Im\xi|/\gamma)\) is at most \((1-e)/R\). In Directions110 choose
\[
 \beta=\frac{1-e/2}{2\pi R},\quad
 \lambda=\pi(1-e/8),\quad
 \cos\theta=e/1000,\quad
 \eta=\tau_s=e/10000.
\]
The two positive tilt arms exist with these choices. Direct inequalities give
\[
 \lambda-AR\beta=3\pi e/8>e,\quad
 \pi\sin\theta-\lambda(\sin\theta+\gamma\cos\theta)>e/4,\quad
 r_0\exp(\gamma\lambda)<3/4.
\]
For the last inequality one can use \(4\alpha_0>3.8,\ \pi<22/7\). Also \(1/\beta<7\). Use the union of \(|v|\le1/4\) and the closed disk with \(\Re(\xi/v)\ge\beta\), adding zero, and put \(v=Nh,\ N=m+C_0,\ C_0=S^3\). All inequalities below allow small open enlargements by their strict margins.

Use the obstacles of Geometry110 with base \(R_s\). Include the seed preimages for the **separation test only**, and a collar of Euclidean width \(\tau_s N\). For every difference \(w\) in this enlarged hull and total weighted length \(\le m+10\) one has
\[
  |w|\le3N,\qquad
  |\Im(\xi w)|\le (q+2\eta+2\tau_s+e/100)N\le(2\pi\beta-e/4)N .
\]
Indeed the tree-path proof bounds each difference before enlargement. The fixed radii, extra shifts and seed points of modulus \(\le2S\) cost at most \(2R_s+4S+40<(e/100)C_0\). The projection bound with \(\xi\) persists under convexification, as does the Euclidean bound. For \(|v|\le1/4\), \(|hw|\le3/4\). Otherwise, for every nonzero integer \(n\), projecting \(w-2\pi i n/h\) gives
\[
 |hw-2\pi i n|\ge |v|\, e/4\ge e/16 .
\]
Always \(|hw|\le21<24\), since \(|v|<7\).

Take \(c_*=2^{-450}, C_*=2^{35}\). The exponential quotient map \(E_h(w)\) has lower and upper Lipschitz constants \(c_*, C_*\) there. To see the lower bound, for \(|z|\le24\) use
\[
 |e^z-1|=2e^{\Re z/2}|\sinh(z/2)|
   \ge (2/\pi)\exp(-12)\operatorname{dist}(z,2\pi i\mathbb Z).
\]
The last inequality follows from the real hyperbolic sine and the sine bound on the nearest period interval. In the difference quotient the additional exponential factor has modulus at least \(\exp(-24)\), since zero is in the convex body. Thus the lower bound is at least \((2/\pi)\exp(-36)\min(1,e/(16\cdot24))>c_*\). The upper bound follows from the same convex body by integrating the derivative. This argument also applies at \(h=0\) by the removable expression.

For completeness the seed estimate follows directly from its implicit equation
\[
   u=(\exp(h(Y_s+\sigma\log u)/(1+h\sigma))-1)/h .
\]
On \(|u-Y_s|\le S/4\) the principal logarithm has modulus below \(2\log S\), and \(|h|\le7/S^3\). With \(w_s=(Y_s+\sigma\log u)/(1+h\sigma)\), one has \(|w_s-Y_s|\le 4\mathcal P\log S+20\mathcal P/S^2<S/20\) and \(|E_h(w_s)-w_s|\le 30/S\). The derivative in \(u\) has modulus below \(10\mathcal P/S<1/2\). Thus \(\Re w_s>R_s+1,\ |w_s|<2S\). All points of the original negative obstacle have real part at most \(R_s\). Injectivity on the enlarged hull therefore excludes the seed from the obstacle image. Real positive meshes along the entire physical track retain the original exclusion in Trees110.

### 5.2. Uniform tree bound

For every point of the allowed spatial domains, \(|s|\le(c_*R_s)^{-1/2}<\mathcal P^{-4900}\); also \(|h|\le 7/S^3<\mathcal P^{-4900}\). In the first contact argument the nonlinear term \(\sigma(1+hu)/(u-\sigma)\) costs at most \(2\mathcal P(1/(c_*R_s)+7/S^3)\). The pullback factor costs at most \(\exp(24)\). Their product is strictly less than \(c_*\eta\), which proves the strict contact margin along every edge. The generator modulus is at most
\[
 V_*=(c_* R_s)^{-1/2}(7/S^3+1/(c_*R_s)).
\]

The primitive acting on \(V G_0\) has norm at most \(P_*\|G_0\|/\sqrt{R_s}\) with \(P_*=2^{1500}\). Indeed the quotient of the even source by \(V\) has norm \(\le\|G_0\|\). In the exterior \(u\) plane the length measure is \(|du|/(2|u|^{3/2})\). Along an outward preimage normal in the collar use speed \(C_*\) and lower modulus \(c_*(R_s+t)/2\) after normal distance \(t\). The collar boundary has perimeter at most \(12N\) before mapping and stays at distance at least \(c_*\tau_s N\) from zero afterward. A radial part outside the enlarged image costs at most \(1/\sqrt{c_*R_s}\) for each of at most two pieces. Hence a sufficient constant is
\[
 C_*(2/c_*)^{3/2}+6C_*(c_*\tau_s)^{-3/2}+2/\sqrt{c_*}<P_* .
\]
This covers any child domain regardless of its total length.

On the rays \(w=1/2+t e^{\pm i\theta}\) the modified kernels in Trees110 satisfy \(|H_\chi^\pm|\le4\pi\exp(-\pi t\sin\theta)\). For \(0\le t\le1\) use \(|\sin(\pi\Re w)|>.95\) and \(|\sin(\pi w)|^2=\sin^2(\pi\Re w)+\sinh^2(\pi\Im w)\). For larger \(t\) the hyperbolic sine suffices. The even kernel also has the numerator \(e^{-\pi|\Im w|}\) from the added constant. The four ray/parity choices with division by \(2\pi\) thus give a factor eight.

Take correction bidisk radius \(\rho_0=1/(2\mathcal P)\). Coefficientwise Cauchy bounds for \(G,J\) are respectively \(\mathcal P\rho_0^{-i-j}\), \(J_*\rho_0^{-i-j}\) with
\[
 J_*=\mathcal P((1-z_*)^{-2}-1),\qquad z_*=2\mathcal P^{1-4900}.
\]
For the latter bound use the zero at simultaneous \(s=h=0\) for every correction, before extracting correction coefficients. These estimates in the recurrence of Trees110 allow the non-unary numerator
\[
 \varepsilon_* =
 J_*+\mathcal P\left[V_*
  \left(1+\frac{8\exp(\gamma\lambda/2)}
    {\pi\sin\theta-\lambda(\sin\theta+\gamma\cos\theta)}\right)
   +\frac{P_*}{\sqrt{R_s}}\exp(\gamma\lambda/2)\right].
\]
Let \(D_*=\mathcal P^{-4}\). Directly \(\exp(\gamma\lambda) D_*/\rho_0<1/2\) and \(4\varepsilon_*<D_*/4\). Thus all weighted tree sums are at most \(D_*\). The difference of consecutive correction truncations at the seed is bounded by \(D_*\exp(-\lambda m)\), on the smaller mesh domain. This last comparison does not require an explicit residual constant from the physical identification argument.

## 6. Physical scalar and the directional contour

Write \(Z_m\) for the seed state from these truncations. Its norm is at most \(\mathcal P\), and the consecutive difference at fixed mesh is bounded by \(10\mathcal P^2 D_*\exp(-\lambda m)<\exp(-\lambda m)\) by Cauchy on the correction bidisk. At zero mesh its limit is the critical seed \(Z_\infty(0)\) by Theorem 129. In particular the exponential increment estimate now bounds the error to that limit. Put
\[
 j_*=\lceil S^{12}\rceil,\qquad m_*=\mathcal M^4.
\]
For \(m\ge m_*\), mesh values in the \(m\)th domain are in the small disk of the \(j_*\)th domain, indeed \(|h|\le7/(m+C_0)<1/(8(j_*+C_0))\). Cauchy at zero for this **fixed** seed approximant and the two geometric tails yield
\[
 \|Z_m(h)-Z_\infty(0)\|\le
 \frac{2\exp(-\lambda j_*)}{1-\exp(-\lambda)}
 +\frac{56\mathcal P(j_*+C_0)}{m+C_0}
 < \frac1{4\mathcal M}.
\]
This step avoids evaluating the finite tree integrals. It uses no unknown convergence rate in the earlier identification with the physical solution. Since also \(|h|<1/(4\mathcal M)\), the stated regular continuation applies. Its scalar approximants \(F_m\) satisfy \(|F_m|\le\mathcal M\), \(|F_{m+1}-F_m|\le\mathcal M\exp(-\lambda m)\) on the smaller domains.

The perimeter of the unscaled mesh union is at most \(2\pi(1/(2\beta)+1/4)<8\pi\), and every boundary point satisfies \(|v|\ge1/4,\ \Re(\xi/v)\le\beta\). With \(\chi=AR\beta<4\), each physical derivative Borel contour costs at most \(64HN\exp(\chi N)\) times the scalar input norm. Apply it first to \(F_{m_*}\), then to its increments on the next domains. The resulting bound for the compact arcs is
\[
 M_c=64 H\mathcal M
 \left[(m_*+C_0)\exp(\chi(m_*+C_0))+
 \exp(\chi(C_0+1))
 \big(S_1(e)+(C_0+1) S_0(e)\big)\right].
\]
Here \(e=2^{-322}\), and \(\lambda-\chi>e\). This is less than \(\exp(\mathcal M^5)\) by \(S_0(e)\le2/e,\ S_1(e)\le4/e^2\), \(C_0\ll\mathcal M\), \(m_*=\mathcal M^4\). The estimates are uniform in direction, and Theorem 129 identifies the normal sum with the physical germ. A contour for a particular \(x\) may depend on its argument. The bound does not require differentiating that dependence or choosing a holomorphic family of directions.

## 7. Allowing a late starting cutoff at fixed slit radius

If \(d=2^{-160}\) is specified first and \(Y_0\) is huge, drop the test \(\tau<1/(3Y_0)\) in Part 1. In \(J_a^*\) replace the initial factor \(eD_0\) meaning \(\exp(1)D_0\) by \(\exp(3\tau Y_0)D_0\). In \(P_a,Q_a\) replace this same factor by \(\exp(\tau Y_0)D_0\). All subsequent terms retain the same geometric ratio. Do not use the small parameter \(e=2^{-322}\) in place of \(\exp(1)\) in Parts 1–2.

For example, suppose on both rays that \(Y_0\le 2Y\), \(Y=\mathcal M^{100}\), \(r<b_0\), and
\[
 1/c,\ 1/r,\ 1/\mu,\ 1/\nu,\ 1/\rho,\ 1/(1-r/b_0)
   \le\mathcal M,\qquad
 B,D,D_e,D_0,D_1\le\exp(Y).
\]
Suppose also the remaining strict tests in Part 1 hold, with \(r\le1\). Then \(n_0\le2Y\), \(P_a,Q_a,J_a^*\le\exp(200Y)\) by direct substitution and \(A<20\). In particular \(M,P<\exp(Y^2)\). The integer \(k_0=2^{4Y^2}\) meets the tests of Part 4 with ample slack. This last example is an implication of the indicated quantitative hypotheses, and requires checking the incoming sectorial constants for any specific application.


## 8. A much smaller symbolic bound by grouping Taylor coefficients

Keep the assumptions of Part 7. If at the single index
\[
 j_\sharp=\lceil4Y\mathcal M\rceil
\]
each sign has \(\|C_{j_\sharp}\|_{b_0/j_\sharp}\le\mathcal M^{20}\), then \(k_0=\mathcal M^{125}\) suffices. In particular this test holds if both \(D_0,D_1\le\mathcal M^{18}\), by telescoping and \(S_0(\nu)\le2\mathcal M\). Directly bounding the displayed product of harmonic factors at the single index is another option. This test concerns the analytic approximants on disks, independently of the normalized error at physical points.

In the **log multiplier only**, Part 2 shows all \(Y_j\) disappear. Hence the terms through \(j_\sharp\) combine exactly into the Taylor coefficients of \(U(t,zv) C_{j_\sharp}(zv)\). Here \(j_\sharp\ge n_0\). At normalized distance \(0\le u\le\Delta\) down the slit, the derivative of the sum through that index in the normalized variable has modulus at most
\[
 AH \mathcal M^{20}(1+5Y\mathcal M^2)
                 \exp(5A u Y\mathcal M^2).
\]
This follows from \(1/b_0<1/r\le\mathcal M\), \(|\zeta|=Au\), and \(j_\sharp\le5Y\mathcal M\). The rest costs at most
\[
 AH\exp(Y)\sum_{j>j_\sharp}(1+j\mathcal M)\exp(-3\nu j/4)
 \le AH\left[S_0(\nu/2)+\mathcal M S_1(\nu/2)\right]
\]
since \(Au/b_0<\nu/4\) and \(\nu j_\sharp/4\ge Y\). The combined normalized derivative is at most \(Y\mathcal M^{24}\exp(5A u Y\mathcal M^2)\) at either end, including the reflected integral and its prefactor. The added exponential in the derivative estimate is harmless when kept inside the slit integral.

Indeed on \(0\le u\le\Delta\), \(\log(1+u)\ge u/2\). For \(k\ge\mathcal M^{125}\) one has \(5AY\mathcal M^2\le k/4\). Both slit contributions together are bounded by
\[
 2Y\mathcal M^{24}\int_0^\infty u e^{-ku/4}\,du
        =32 Y\mathcal M^{24}/k^2<G/(4k).
\]
The outer contour still has modulus bound \(\exp(201Y)\) by Parts 5–7 since \(\mathcal M^5<Y\). Its strict test from Part 4 follows from \(k\Delta/4>202Y\) and \(16/\Delta<\mathcal M\). Thus \((-1)^nB_n>0\) for every \(n\ge \mathcal M^{125}+1\). The index is still extremely large.


### Starting the log multiplier earlier

The stronger incoming bounds in Rim112 permit
\[
                  k_0=2^{340}Y.
\]
Use its \(c=b=2^{-12},\ p=2^{-24},\ r=2^{-18},\ \nu=2^{-90}\), and take \(b_0=2^{-13}\), \(\mu=\nu\). The exponent \(\rho\) of Part 1 is the decay rate of the scalar proposal increments, distinct from the probe-position ratio called \(\rho\) in Rim112. One may use \(\rho=1/2\) if the full-disk increment bound is \(\mathcal M^{10} e^{-m}\). The tests on \(\tau=2Ad\) then hold, with the late-start convention of Part 7. Take \(Y_0=Y\), so \(cY\) and \(rY\) are integers.

Take \(j_\dagger=\mathcal M^{40}<n_0\). Before the first Taylor expansion in the log multiplier, split
\[
 C_{n_0}=C_{j_\dagger}+
    \sum_{j=j_\dagger+1}^{n_0}(C_j-C_{j-1}).
\]
Each coefficient identity is exact at the origin. This is allowed **after** identifying the log multiplier because its Taylor expression is independent of the lower integration cutoffs. The entire-part bounds of Part 7 still use \(Y_0\). No jump comparison before \(Y_0\) is being assumed. Each increment in this enlarged index range has norm \(\le 2e^{-\nu j}\) on its disk and \(\|C_{j_\dagger}\|\le\mathcal M^4\). Hence on the two slits the normalized derivative is bounded at each end by
\[
 AH\big[\mathcal M^4(1+2^{13}j_\dagger)
       e^{2^{13}Au j_\dagger}
      +2(S_0(\nu/2)+2^{13}S_1(\nu/2))\big]
 \le \mathcal M^{45}e^{2^{13}Au j_\dagger}.
\]
Now \(2^{13}A j_\dagger\le k/4\), so both slit contributions cost at most \(32\mathcal M^{45}/k^2<G/(4k)\) together. The outer contour still obeys Part 7 with modulus \(\le\exp(201Y)\). Its test holds since \(k\Delta/4\ge 2^{15}Y>202Y\). This gives the stated cutoff, with the physical index \(n\ge 2^{340}Y+1\), subject to the local input bounds.

