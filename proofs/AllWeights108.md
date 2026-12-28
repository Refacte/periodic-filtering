# All positive spatial weights and two scalar observations

Use the hypotheses and notation of Sections 451–473. This proof assumes the compact strip and wedge estimates and the projected sharpness there. The extension uses the forward equations of the same physical orbit. The radius of its initial value remains an unknown.

## Statements

Write \(R_0=\mathfrak b(S_{\cdot,0})\ge 2\pi a\), \(H_*=\mathfrak b(\mathcal H)=\mathfrak b(\Omega)\), \(D=\min(R_0,H_*)\). Allow infinity. Fix any nonzero real row \(L\). Then for **every \(b>0\)**,
\[
 R_{LS}(b)=R_S(b)=\min(2\pi b,R_0),\qquad
 R_{LV}(b)=R_V(b)=\min(2\pi b,D).
\]
At each fixed position the two vector radii are \(R_0,D\) respectively. Two consecutive scalar observations in row \(L\) have the same respective radii as a pair at any sufficiently large fixed position. In fact, for the centered array alone a single such scalar observation suffices. The starting position in these scalar assertions may depend on \(L\).

The zero measure and logarithmic limit of Theorems 113–114 hold also on the union of the open strip with \(|t|<R_0\), meaning local convergence and counts on compact continuity sets for the limiting measure. For the rectangle formula the closed rectangle must be in this union.

For either array and either norm, let \(F=R_0\) for the centered case or \(F=D\) for the omitted-displacement case. The only possible limiting value of \(x/n\) along rate-attaining sequences is \(1/b\) when \(2\pi b<F\), and zero when \(2\pi b>F\). At equality both occur, and all limit points belong to \([0,1/b]\). At equality in the omitted-displacement case with \(D<R_0\) no interior point occurs.

## 1. Fixed-position identities

Analytic germs of finitely many formal inputs preserve a common lower bound on their derivative Borel radii. Expand about the input constants. On a closed subdisk all positive-degree input transforms are bounded by \(M\), enlarged to include the mesh. Degree \(p\) in these changes contributes at most \(C_0(C_1 M)^p |t|^{p-1}/(p-1)!\) by the convolution simplex. Hence this expansion is normally convergent on smaller disks. In particular analytic coordinate changes with analytic inverses preserve the joint radius. The same argument works on a star-shaped Borel continuation domain using the compact union of segments from zero to points of a compact set.

Write \(S_k\) for the formal pair, \(\Delta=\Omega-\omega\), and \(V_k=S_k-t_k\Delta\), including the original constant at each site. The identities for positive coefficients follow by truncation at the preceding degree. The regular backward maps and their forward inverses are analytic near each critical point by both Jacobian determinants in Section 447. Thus the fixed \(S_k\) all have radius \(R_0\). The boundary equation is
\[
 \Psi(\epsilon,V_0+t_0\Delta)=0.
\]
Its derivative with respect to the last scalar at the base point is \(2 f_y\Lambda t_0=f_y\ne0\) by Ray106.md, Part 2. Consequently \(\Delta\) and \(S_0\) are analytic germs of the mesh and \(V_0\). It follows that
\[
 \mathfrak b(v)=\mathfrak b(V_0)=D.
\]
This rules out a hidden cancellation at a tie even beyond the original strip. Ordinary convergence of \(V_0\) is likewise equivalent to simultaneous ordinary convergence of \(S_0,\mathcal H\) by the gauge identity.

For each finite \(k\) let \(G_k\) be the forward chain from site zero, \(Q_k=\partial_S G_k\) at the base point, so \(Q_0=I\), \(Q_{k+1}=P_k^{-1}Q_k\) and \(Q_kt_0=t_k\). For an independent pair \(W\) near the initial value solve the same implicit equation for \(\Delta(\epsilon,W)\). The germ
\[
 W\longmapsto G_k(\epsilon,W+t_0\Delta(\epsilon,W))-t_k\Delta(\epsilon,W)
\]
has derivative \(Q_k\) at the base point because the displacement terms cancel. It takes \(V_0\) to \(V_k\), so each \(V_k\) has radius \(D\).

## 2. Why two scalar observations suffice

Let \(C,E\) denote the equilibrium current and delayed Jacobians at criticality, and \(C'[u],E'[u]\) their state derivatives. We use the normalization in Section 353. Put
\[
 u=(1,\chi)^t,\qquad v_f=(1,\chi-2\alpha)^t,\qquad
 P=-C^{-1}E .
\]
The first row and the pencil determinant give \(P u=-u\), \(P v_f=-r v_f\), since \((1-r)/(1+r)=\alpha\). In particular the fast slope uses a minus sign. For the critical orbit, with \(A\) as in Section 470, write \(d_k=\pm A x^{-1/2}\) with alternating sign. From the fixed prefix and the critical coordinate, the current and delayed states in excess coordinates are \(d_k u+O(x^{-1})\) and \(-d_k u+O(x^{-1})\). Thus
\[
 P_k=P+d_k P_1+O(x^{-1}),\qquad C P_1=E'[u]-C'[u]P .
\]
The sign here uses the opposite displacement at the delayed state.

Neither eigenline of \(P\) is preserved by \(P_1\). For \(u\), the vector \(CP_1u=(E'[u]+C'[u])u\) has zero first component and nonzero second component. Indeed the quadratic equation in Section 470 makes it \(-2(C+E) f_2(0)/A^2\), nonzero because \(C+E\) is invertible and \(f_2(0)\ne0\). The first component of \(Cu\) is \(2\).

For the other line use \(U,J\) for the local functions denoted \(U,V\) in Section 353, so \(J=4 e^{\alpha t}\sinh(\alpha p)/p\) in width \(p\). Now \(E v_f=r C v_f\) gives \(2U'v_f=J'v_f\). Hence the two vectors to compare are
\[
 C v_f=\begin{pmatrix}2(1+\alpha)\\-J'v_f/(2\alpha^2)\end{pmatrix},\quad
 C P_1 v_f=\begin{pmatrix}2(1-r)(\chi-\alpha)\\-r J''(u,v_f)/\alpha^2\end{pmatrix}.
\]
Both derivatives of \(J\) in these expressions are negative. To see this, \(\partial_p\log J=\alpha/\chi-1\), \(\partial_t\log J=\alpha\), and \(\partial_{pp}\log J=1-\alpha^2/\sinh^2\alpha\) at equilibrium. Using \(\alpha=2\chi/(1+\chi^2)\) gives
\[
 J'v_f/J=1-2\alpha^2,\qquad J''(u,v_f)/J=\alpha^2(\chi^2-\chi^{-2})/2.
\]
The positive solution \(\alpha\) of \(\tanh(2\alpha)=\alpha\) exceeds \(3/4\) by strict concavity and \(\tanh(3/2)>3/4\). The two displayed vectors therefore have positive second entries and opposite first signs. They cannot be parallel.

It follows that for every fixed nonzero \(L\), \(L,LP_k^{-1}\) are independent for all sufficiently large \(k\). If \(\ker L\) is not an eigenline, use continuity. On an eigenline the transverse coefficient from \(d_k P_1\) is nonzero and dominates the remainder. Invariance of a line is equivalent for an invertible map and its inverse. Thus the Jacobian with rows \(LQ_k,LQ_{k+1}\) is invertible. The analytic inverse theorem applied to the two scalar germs of Section 1 recovers \(S_0\) from \(LS_k,LS_{k+1}\), and \(V_0\) from \(LV_k,LV_{k+1}\), in each case including the mesh. This proves the paired observations statement.

### A single observation of the centered pair

Choose a nonzero real \(z\in\ker\Lambda\). The vector \(q_k=Q_k z\) has norm at least \(c e^{ak}x^{3/2}\). Indeed \(\det(t_k,q_k)=\det(Q_k)\det(t_0,z)\), with \(|\det Q_k|\asymp r^{-k}\) by telescoping and \(\|t_k\|\asymp x^{-3/2}\). In the basis \(u,v_f\), \(P_k^{-1}=\operatorname{diag}(-1,-1/r)+d_k N+O(x^{-1})\) with \(N_{12}\ne0\) by the preceding fast-line calculation and differentiation of the matrix inverse.

Eventually the second coordinate of \(q_k\) dominates the first in modulus. This cone is forward invariant for large \(k\) by the strict gap. If it were never entered, growth of the first coordinate would be bounded by a product of \(1+O(x^{-1/2})\), contradicting the determinant lower bound. In the cone the ratio \(z_k\) of first to second satisfies \(|z_{k+1}|\le c_1 |z_k|+O(x^{-1/2})\) with \(r<c_1<1\). Geometric summation gives \(z_k=O(x^{-1/2})\), and expanding one more time yields
\[
 z_{k+1}=r z_k-r N_{12}d_k+O(x^{-1}),\qquad
 z_k=\frac{r N_{12}}{1+r}d_k+O(x^{-1}).
\]
For the second estimate subtract the displayed particular term, use \(d_{k+1}=-d_k+O(x^{-3/2})\), and sum the geometric recurrence. Thus \(Lq_k\ne0\) eventually, including when \(Lv_f=0\). The two rows of \(W\mapsto(\Psi(\epsilon,W),L G_k(\epsilon,W))\) at the initial pair are independent. Setting the first output to zero recovers \(S_0\) analytically from the mesh and \(LS_k\). No uniformity over moving \(L\) is claimed.

## 3. The forward estimate beyond the determinant threshold

Fix \(|\nu|=1\), \(T<R_0\), \(\theta>\tau|\Im\nu|\) and \(\ell(t)=\theta\Re(\overline\nu t)\). On a sufficiently narrow wedge about \(\nu\), for \(0<|t|\le T\), we claim
\[
 \|U_k(t)\|\le C |t|^{-1/2} e^{x\ell(t)}. \tag{1}
\]
If \(T\tau|\Im\nu|<a\), Theorem 111 gives this by using a slightly smaller slope below \(a/T\). Otherwise choose \(R\) with
\[
 a/\theta<R<a/(\tau|\Im\nu|)\le T.
\]
The same argument starts (1) through \(R\). Narrow the closed angular interval so that \(\ell(t)\ge a+\gamma\) for \(R\le |t|\le T\) there, with fixed \(\gamma>0\). This strict overlap is what permits changing the direction of the spatial solve.

Use the analytic forward maps at each site. Their Taylor bounds are uniform by convergence of the critical states to equilibrium, the invertible equilibrium Jacobian and the finite number of other sites. Their derivative Borel equations have the form
\[
 U_{k+1}=P_k^{-1}U_k+b_k+N_k(1,U_k)
\]
where \(b_k\) is uniformly bounded and \(N_k\) consists of convolutions of at least two slots with analytic coefficient bounds as in Section 458. These identities hold on the whole disk of radius \(R_0\) at each fixed site by Section 1. Uniform control over the sites is the issue.

For a finite interval of sites \(0\le k\le K\), the linear recursion \(w_{k+1}=P_k^{-1}w_k+g_k\) satisfies
\[
 \max_{k\le K} e^{-\beta(1+k)}\|w_k\|
 \le C_\gamma\left(\|w_0\|+\max_{k<K}e^{-\beta(1+k)}\|g_k\|\right)
 \qquad(\beta\ge a+\gamma).
\]
Indeed in the eigenbasis the limiting inverse norm is \(e^a\) in maximum norm. Beyond a fixed index it is at most \(e^{a+\gamma/2}\), giving a geometric series after weighting. The finite prefix changes only the constant.

Suppose (1) is known through \(R'\ge R\). On \(R'\le |t|\le\min(R'+d,T)\) take \(d<R/8\), \(q=1-2d/R'>1/2\) and split each convolution simplex at its largest fraction \(q\) as in Section 459. If all fractions are at most \(q\), every argument lies in the known range. Its weighted sum is bounded by the convergent simplex estimate with the previous constant. Otherwise one large slot has fraction above \(q\). All other arguments have total modulus at most \(3d\). Their integrated kernel is bounded by \(C |v|^{-1/2}e^{x\ell(v)}\) with \(C\) fixed from the initial range through \(R\). This follows by the simplex estimate with one fewer slot, including the factor counting choices of large slot. Integrate along the original radius. The part where the large argument stays in the known range is bounded, as is a mesh slot. The remaining part costs at most \(2C\sqrt{3d}\,M_K\) in weighted norm, where \(M_K\) is the supremum of \(e^{-x\ell(t)}\|U_k(t)\|\) in the new range for \(k\le K\). This is finite for each \(K\) by separate holomorphy on the disk. There is no change of spatial site within a convolution on the forward side.

Apply the finite linear estimate with \(\beta=\ell(t)\) and use bounded \(U_0\) on the compact disk through \(T\). We obtain
\[
 M_K\le C_{R'}+2C_\gamma C\sqrt{3d}\,M_K.
\]
Here \(C_{R'}\) may grow at each step, independently of \(K\). The multiplier of \(M_K\) uses only the initial short range and the fixed gap. Choose \(d\) once to make it below \(1/2\), then take all \(K\) and a finite number of steps. This proves (1), absorbing the bounded factor \(\sqrt T\) on the added range. No assertion about convergence beyond \(R_0\) was used.

## 4. Sharpness, radii and locations

By (1), Theorem 111 and the small-disk estimate in Section 461, the uniform compact upper indicator is still \(\tau|\Im t|\) on the union in the statement. The continuations agree on the connected overlap. A strict deficit on a disk for any subsequence would propagate by the subharmonic argument of Section 464 within the connected upper half of this union, using reflection as necessary. This would give a deficit on an interior disk in the original strip, contrary to Sections 468–471. The area mean and distributional arguments apply unchanged on the enlarged domain. In particular all projected radii \(R_{LS}(b)\) and the vector radius are at least \(\min(2\pi b,R_0)\) by Cauchy bounds on smaller disks. When \(2\pi b<R_0\) a larger radius contradicts sharpness on a disk just above the line \(\Im t=2\pi b\) inside \(|t|<R_0\). At and beyond equality use a fixed scalar pair from Section 2, or the vector at zero, for the opposite bound.

For \(V\) the subtraction \(t_k\Delta\) with bounded \(t_k\) gives the asserted lower bound on the radius, and the fixed pair gives the upper bound \(D\). When \(2\pi b<D\) the centered term has strictly larger exponential coefficient rate than the subtraction, so its rate persists. This proves the formulas without a cancellation assumption.

For \(2\pi b<F\) tilt \(b\) slightly in both directions as in Section 473. For \(2\pi b>F\) tilt to \(b-s\) still above the threshold to exclude \(x/n\ge\eta>0\). At equality the same left tilt as in Section 473 excludes \(x/n\ge 1/b+\eta\). A diagonal sequence from below attains \(1/b\), while a fixed scalar pair or vector gives zero on a subsequence. At a tie with \(D<R_0\) the centered rate has a strict gap away from \(1/b\), and the displacement term has a strict gap on \(x/n\ge\eta\). This excludes every closed interval strictly between the two locations.

A further consequence for \(S\) follows by taking neighborhoods of \(x/n=q\). For \(q>0\) and \(q\ge 2\pi/R_0\) the limit, as the neighborhood shrinks, of the limsup unweighted factorial-normalized root rate there equals \(\mathrm e\,q/(2\pi)\). Use \(b=1/q\) for the upper bound and an attaining sequence for the lower. For smaller \(q\) when \(R_0<\infty\), the weight \(R_0/(2\pi)\) gives the upper bound \(e^{qR_0/(2\pi)}/R_0\). These statements apply to each fixed row as well, and with \(D\) for \(V\).

## 5. Consequences for the physical series

The centered and omitted-displacement curves can now be compared for arbitrary positive weights. A strict separation at any one weight proves \(H_*<R_0\), identifies \(H_*\) as the lower plateau and implies ordinary divergence. Equal curves for every weight are equivalent to \(H_*\ge R_0\). They would not decide ordinary convergence, even if both fixed-site radii were infinite. The proof does not locate a finite singularity or bound the exponential type of the displacement at infinity. No numerical inference is required.
