# The sharp displacement, the moving cutoff and the hierarchy of logarithms

This review concerns Theorem 93 and the derivative estimates used to identify the physical scale. Line numbers count blanks. T, S, J and V refer to [Wide102.tex](../paper/Wide102.tex), [Shift102.md](Shift102.md), [jet102.py](../computations/jet102.py) and [singlelog102.py](../computations/singlelog102.py). We use [Chart102.md](Chart102.md), [Inversion102.md](Inversion102.md) and the earlier scalar and continuum inputs cited there. Part I gives the line audit. Part II gives the scale derivatives for a numerical enclosure of \(K\). Part III proves an extension at arbitrary fixed asymptotic order by a Taylor recurrence on a longer strip.

## I. Audit of the sharp displacement

**T 83–97, S 5–28.** All \(h\)-derivatives here refer to \(h=-\log(1-\epsilon)\), so the degree spacing is \(h/2\). At zero \(d\epsilon/dh=1\), but \(d^2\epsilon/dh^2=-1\). The latter matters for the second derivative of the scale. The symbol \(W\) in \(l=(2W)^{-1/2}\) is the scalar of §348. It does not denote a pointwise norm weight. The two moving quantities \(\Omega_h\) and \(\omega_\epsilon\) have different normalizations.

**T 99–105, S 32–49.** The 119 retained equations are holomorphic near zero mesh because the quotient by \(h\) in the shift has a removable singularity. The physical relation \(\det M(-\mu)=0\) extends holomorphically by the scalar implicit function theorem. The omitted first-order row then follows analytically. Only on this physical curve do all the low residual coefficients vanish. For \(q=\xi^2,\ u=1/q\), inserting \(U=e^{-hy}u\) gives
\[
 h y=(1+h\rho_h)\log(1+hu)-h\rho_h\log u .
\]
The formula is unambiguous on a real right ray and its bounded-height neighborhoods used below. No principal logarithm of the full periodically rotating \(u\) on the whole band is needed. If \(d=q(y)/q(y+1)=1+(q+h)D\), then
\[
 (1+h\rho_h)\log(1+hD)=h(1+\rho_h\log d).
\]
At \(q=0\), \(d=e^h\). Differentiation there gives \(D_q=\rho_h d_q/(1+h\rho_h)\) and \(d_q=(e^h-1)(1+h\rho_h)/h\). Thus the cubic term of \(-\xi/\sqrt d\) has **positive** coefficient \(\mu\epsilon(1+h\rho_h)/(2h)\).

**S 51–60, T 100–105.** At fixed \(h>0\) write \(v=h^{(1+h\rho_h)/2}e^{-hy/2}\) and \(k=(1+h\rho_h)/2\). Inverting \(\xi=v(1+\xi^2/h)^k\) at zero gives linear coefficient one. The correction estimate for the exact solution identifies the linear term, but by itself gives only \(O_h(v^2)\). To recover the higher terms one has to substitute the polynomial into the equations. The residual vanishes through degree 60, and the matrices \(M((-\mu)^n)\) for \(n\ge2\) are invertible since \(0<\mu<1\) and the other root is \(-1/(r\mu)\). Induction gives equality through degree 60. The cubic term of the center polynomial is zero, so the cubic of the original center is \(t_3=k/(hl_h^2)\). In §348, \(T^o_1=1\) and \(P_3=\epsilon t_3\), whence
\[
  h t_3=W\{1+(1/2+\gamma+\gamma_0)h+O(h^2)\}.
\]
This gives \(2p'(0)=\rho-1/2-\gamma-\gamma_0=-b-1/2\) exactly.

**T 107–111, S 154–178, J 21–46, V 6–31.** The linearized unknowns are scaled by \(4^{-j}\). The unscaled response at index \((1,1)\) is four times row 1 in zero-based indexing. Row 118 represents the unweighted scalar. There is a minus sign in the response matrix. Its first column is multiplied by \(a_0=-D_-/(2G_{\alpha,-})\), its second by one. At fixed argument substitution the term \(-2R_1/\alpha\) from differentiating the residual denominator vanishes in retained orders by the critical residual identities. Omitting it from the full high-order calculation would be incorrect. J 66 includes it there. With the bounds for \(\omega\) from the collar one obtains the stated strict intervals. Checking the overlap of the first derivative with the exact tilt identity tests the implementation only.

**S 164–178, V 33–89.** Substituting \(\xi=v+c_3 v^3+c_5v^5+O_h(v^7)\) gives \(c_3=k/h\) and \(c_5=k(5k-1)/(2h^2)\). In \(t_5/t_3^2\) the even powers make no contribution and the frozen cubic makes none. This yields \(5/2-1/(1+h\rho_h)+4h^2[\xi^5]t_h/(l_h(1+h\rho_h)^2)\). Thus in solving for \(\rho'_0\) one adds \(\rho^2\) and subtracts \(4[\xi^5]t_0/l\).

The second calculation solves \(G=0\) through degree three in \(h\). Its coefficient at order \(i\) changes by \(G_{\alpha,-}\) times the change of the \(i\)-th input coefficient. The recurrence for \(S_j\) follows by multiplying \(S(\alpha(1+a))\) by \(1+a\). With \(s(n)=\lfloor(n-1)/2\rfloor\), the extra power \(s(n)-s(i)-s(n-i)\) is zero for two odd children and one otherwise. At odd output the top split always supplies one \(h\), so stripping that factor at the top alone is correct. The constant term of the odd divisor is exactly zero at criticality, its linear coefficient is \((n-1)D_-/2\) for \(n=3,5\). Hence the three retained higher terms suffice after division. The even denominator is a unit. The scaled quotient \(T[5]/T[3]^2\) cancels both powers of \(h\). The comparison uses the same critical coefficient \([\xi^5]t_0\), but computes the varying part independently of the inverse of the 119 by 119 matrix.

### The moving endpoint

**T 114–117, S 64–78.** Take \(N=\lfloor h^{-1/2}\rfloor\). The manuscript includes one additional unit in the terminal strip. Either convention works, since the argument at \(y+1\) needs a buffer. Fix the imaginary bound first and take \(X_0\) large depending on it. With \(u=xU,\ z=\tau x\) and \(\Re y=x\), the scalar equation reads
\[
 \frac{\log(1+zU)}z-1+(1-y/x)
 +\frac{\rho_\tau}x\{\log(1+zU)-\log x-\log U\}=0 .
\]
The quotient is continued at \(z=0\). Its difference from \(U\) is \(O(|z|)\) uniformly on \(|U-1|\le1/4\). The other small terms cost \(O((1+\log x)/x)\), giving a simple root by Rouché. Decrease the allowed \(|\tau|x\) so the same argument applies to \(y+1\). On the real physical interval the large root agrees with the constructed one by the right-ray choice, then by continuation in \(y\). The one-step solution map is analytic in an independent input \(\xi\), in the next correction \(w\), and in \(\tau\) near the origin by invertibility of the current linear part. Substituting \(\xi=\xi_\tau(y)\) gives the claimed disk. The disk concerns this local step only.

**T 117–123, S 78–90.** At zero incoming correction implicit inversion of the polynomial defect costs \(O(x^{-61/2})\) uniformly on the parameter disk. The Lipschitz bound in \(w\) gives \(O(x^{-61/2}+|w|)\) for the full step, and Cauchy on a smaller disk gives (5), with \(w\) held fixed. In differentiating with respect to \(w\), the actual current solution at incoming zero differs from the polynomial by the defect order. This accounts for the difference between the derivative and \(-Q^{-1}V\). The change of frame from the deformed one to the critical one is harmless at large \(x\) since both are uniformly invertible there.

A bound \(C h x\) on the change of the derivative would not guarantee the particular gain \(1+8/x\) at \(x\) near \(N\), because \(hN^2\) approaches one. The proof subtracts the limiting constant matrix first. The analytic step changes by \(O(|\tau|+|\xi|)=O(x^{-1/2})\) in this derivative on the parameter disk. Cauchy therefore gives a change \(O(h\sqrt x)\) on the real segment, which is \(o(1/x)\) uniformly up to the moving endpoint. The incoming correction changes the derivative by \(O(x^{-18})\). Increasing \(X_0\) and then decreasing \(h\) gives (6).

An independent repair if one keeps only the crude \(Chx\) bound is to choose \(N_\kappa=\lfloor\kappa h^{-1/2}\rfloor\) with a fixed small \(\kappa>0\) chosen after \(C\). For \(x\le N_\kappa+2\) this cost is at most \(4C\kappa^2/x\) for sufficiently small \(h\). All subsequent terminal inequalities still hold since \(N_\kappa^{-2}=O_\kappa(h)\). This provides the same derivative conclusion without the subtraction.

**T 125, S 92–118.** The product estimate follows from \(1+8/u\le(1+1/u)^8\). With \(x_j=x+j\), stop at the first \(x_j\in[N,N+1)\). The bound on the individual corrections at the last point is \(O(N^{-18})\). The transported terminal contribution is therefore \(O(x^{-8}N^{-10})\), which fits both required remainders since
\[
 N^{-10}\le C h x^{-8},\qquad N^{-10}\le C h^2 x^{-6}\qquad (x\le N).
\]
For the first variation use the difference of the steps at the limiting next correction. Its size is \(O(h x^{-17})\), giving the summable powers \(x_j^{-9}\) after multiplying by the gain. The resulting \(\Delta=O(hx^{-16})\) extends to the terminal unit interval directly from (4). The inhomogeneous series for \(g\) uses the limiting ray, including all its points past \(N\). Its tail from index \(J\) on is \(O(x^{-8}(x+J)^{-8})\) by the same product bound. No interchange of a moving-endpoint limit and an infinite derivative is needed.

For the second-order error, take the pure parameter Taylor expansion first at the fixed limiting next correction. This costs \(O(h^2x^{-16})\). The mixed and next-correction terms then cost \(O(hx|\Delta|+|\Delta|^2)=O(h^2x^{-15})\). Multiplying by the gain gives powers \(x_j^{-7}\). Summing and using the terminal bound above proves (7). The series order in products is essential because the matrices need not commute, and the character is switched on every step.

### Passing to the radius

**T 127, S 120–129.** Transfer first to the delayed fold disk by finitely many regular implicit steps. On the real right strip the analytic correction lies in the same uniqueness ball as the limiting solution for small \(h\). This follows from the polynomial displacement tending to zero on fixed disks and the small correction bounds in Chart102 and Infinity100, with invertibility and a uniform neighborhood from the bounded second derivatives. On the remaining regular tiles the gluing tests in Inversion102 give the corresponding agreement. Take slightly smaller disks when differentiating in \(y\). In the fixed collar variables the determinant of the Jacobian of \(({\cal R},{\cal R}_\zeta)\) at the stationary point is \({\cal R}_y{\cal R}_{\zeta\zeta}\ne0\). Solving the first row gives \(\Omega'_0=-\dot{\cal R}/{\cal R}_y\), with the derivative at fixed coordinates including both the explicit rate dependence and the change in delayed inputs. Applying the inverse to the full system on the smaller disk controls the \(O(h^2)\) displacement error. Attempting to differentiate one of the colliding roots at fixed \(y=\omega\) would encounter the zero divisor \({\cal R}_\zeta\).

**T 129–131, S 131–152.** Both coordinates normalize \(t_1=1\). The small positive real exponential thus maps their first singularity to the same argument. The positive simple fold is genuine because the selected center has nonzero square-root coefficient. The two radius formulas have the same sign of the negative fold term. In particular
\[
\begin{aligned}
 p(h)&=p'(0)\epsilon+\tfrac12(p'(0)+p''(0))\epsilon^2+O(\epsilon^3),\\
 \log(h/\epsilon)&=\epsilon/2+5\epsilon^2/24+O(\epsilon^3),\\
 h\rho_h\log h&=-\rho\epsilon L+\epsilon^2(\rho/2-cL)+O(\epsilon^3L),\\
 h\Omega_h&=\epsilon\omega+\epsilon^2(\omega/2+\Omega'_0)+O(\epsilon^3).
\end{aligned}
\]
The linear nonlogarithmic term in the normalized log radius is \(-(b+\omega)/2\). The second-order terms are \(K-cL/2\) with \(K\) as in S 150. Thus the displacement in the original tilt is \(c\epsilon L-2K\epsilon+O(\epsilon^2 L)\), and expanding the exponential adds the cross term \(\rho(b+\omega)L/4\) to the single logarithm at order two. All signs agree with (1). This verifies the moving cutoff proof under the earlier analytic and inclusion hypotheses.

## II. The finite derivatives in the constant

Write \(T(h)=h t_3(h)=T_0+T_1h+T_2h^2+O(h^3)\) in the original coefficient normalization. The cubic identity implies
\[
 2p(h)=\log(1+h\rho_h)-\log(T(h)/T_0).
\]
In particular
\[
 p'(0)=\tfrac12(\rho-T_1/T_0),\qquad
 p''(0)=\rho'_0-\rho^2/2-T_2/T_0+\tfrac12(T_1/T_0)^2.
\]
The \(T_2\) here is a Taylor coefficient rather than a second derivative. These formulas avoid solving a second 119-row system.

Run [psecond103.py](../computations/psecond103.py) from the package root with Python 3.12 and python-flint 0.9.0. The verifier raises the scalar precision of V to 1024 bits and uses 820 bisections of the critical interval. It uses the quintic value of \(\rho'_0\) in the displayed formula, then checks a second computation using the matrix response. For this second check it forms the uneliminated current and delayed equations directly. The exponential coefficients in the original degree variable follow from \((\exp F)'=F'\exp F\), and the coefficients of the hyperbolic sine quotient follow by division by \(1+a\). Evaluating each residual row with the new coefficient pair equal to \((0,0),(1,0),(0,1)\) extracts the forcing and both columns because the rows are affine in the highest degree. The physical rate is solved from the determinant itself through third order in \(h\). The degree-two system is nonsingular. At degree three \(\det M((-\mu)^3)\) vanishes simply by the two distinct multiplier roots, so dividing this determinant by \(h\) before Cramer's rule gives the scaled cubic directly. The two calculations agree on the rate through order three, on the scaled cubic through order two, and on both scale derivatives. No finite difference in \(h\) is used.

The [transcript](../computations/psecond103.log) gives the following values, each within \(10^{-30}\) of the decimal shown.
\[
\begin{aligned}
 p'(0)&=-0.101406989585522796444049317756,\\
 p''(0)&= 0.190027135696103462911420507834,\\
 k_0=\frac{p'(0)+p''(0)}2+\frac5{48}+\frac{\rho}4
     &=0.618712057220993515911335511573 .
\end{aligned}
\]
The remaining input to \(K=k_0-\omega/4-\Omega'_0/2\) is the fold computation. The proof of the scale derivatives alone does not bound the fold derivative.

## III. Arbitrary fixed order by a recurrence for Taylor coefficients

Here is an independent extension of the cutoff argument. It uses the triangular critical construction in §§353–356 and the fixed 60-degree certificate to identify the solution. The order of the approximating polynomial may grow with the requested asymptotic order. No bound uniform in that order is claimed.

**Claim.** For every integer \(P\ge1\), with \(L=\log(1/\epsilon)\), there are real numbers \(d_j,c_j\), consistent across orders, such that
\[
 \log\frac{R_\epsilon}{l\sqrt\epsilon}
   =\sum_{j=1}^{P}\epsilon^j(d_j+c_j L)
      +O_P(\epsilon^{P+1} L).
\]
Consequently the normalized radius has polynomials in \(L\) of degree at most \(j\) at order \(j\), with remainder \(O_P(\epsilon^{P+1}L^{P+1})\). The original tilted exponent \(\omega_\epsilon\) has an expansion with at most one logarithm at each positive order, by taking one additional order in the displayed formula. We do not assert convergence of these asymptotic expansions. With the existing chart of degree 60 the argument below already gives a polynomial for \(\Omega_h\) through \(h^{11}\) with \(O(h^{12})\) error.

### 1. Extend the finite equations

Fix any \(m\ge30\), using the polynomial pair through degree \(2m\). Use exactly the residual and substitution of Chart102 with scalar parameter \(\sigma\). Hold the cubic center coefficient zero, prescribe the last odd center coefficient of degree \(2m-1\) at any fixed real value, and omit the second equation at degree one. For \(m=30\) take the old prescribed value. This gives \(4m-1\) retained equations for \(4m-1\) unknowns, including \(\sigma\).

At criticality, eliminate the first row at odd degrees for the width, and both rows at even degrees by \(M(1)\). The remaining odd rows are tested against the left null vector of \(M(-1)\). Their triangular pivots are as follows.

* At degree three the equation up to a nonzero multiplier is \(D_-(T_1/2-W T_1^3)=0\). At \(T_1=l\) its derivative is \(-D_-\ne0\).
* The first dependence on \(\sigma\) in the shifted argument occurs at degree five. At \(h=0\), \(d=1+\xi^2(1+\sigma\log d)\) and \(X=-\xi/\sqrt d\), so \(\partial_\sigma X=\xi^5/2+O(\xi^7)\). The derivative of the projected residual at degree five is \((l/2)v^\top M'(-1)p\), where \(v^\top\) and \(p=(A_*,1)^\top\) are the left and right null directions and prime denotes the derivative in the multiplier. This is nonzero because \(\det M\) has a simple root there and \(\operatorname{adj}M(-1)\) is a nonzero multiple of \(p v^\top\). Compatibility in §355 identifies \(\sigma=\rho\).
* At degree \(n+2\) for odd \(5\le n\le2m-3\), the coefficient of \(T_n\) after elimination is \(-M_{21}(-1)D_-(n-3)/2\) with the projection of §356. The argument there is independent of the truncation length. In fact, only the leading shift of the varied odd term and the cubic interaction with the leading pair and its induced even term enter. Any coefficient of \(T_{n+2}\) is annihilated by the left projection. The last odd coefficient has no remaining projected equation to solve.

The elimination thus gives an invertible Jacobian and a critical solution with all coefficients through degree 58 matching \(m=30\). By the analytic implicit function theorem we obtain \(f_{m,h},\sigma_m(h)\), with first center coefficient \(l_m(h)\), near \(h=0\). The omitted equation follows on the physical analytic branch. In particular the residual vanishes through degree \(2m\) in \(\xi\), even for small complex \(h\).

### 2. Identify the solution on a right half-plane

Constants in this argument may depend on \(m\). Use the coordinate of Chart102 with \(\sigma_m(h)\). Choose \(X_m\) sufficiently large and then \(h>0\) sufficiently small that \(h X_m\le1\). For \(x=\Re y\ge X_m\), write
\[
 d=e^{-hx},\qquad \phi=(1-e^{-hx})/h,\qquad T=d/\phi,\qquad p_y=(1-e^{-hy})/h.
\]
At zero mesh the limits are \(1,x,1/x,y\), respectively. Uniformly at all imaginary heights, \(\Re p_y\ge\phi\ge X_m/2\), and at positive mesh \(|p_y|\le 2/h\). Solve (5) in Chart102 on the disk of radius \(3\log(2|p_y|)\) about \(p_y\). The correction is bounded by \((\rho+o(1))(\log(2|p_y|)+\pi)\exp(2h(\log(4/h)+\pi))\) at positive mesh, and the derivative is \(O(1/|p_y|)\). The disk avoids the nonpositive real ray since \(\Re p_y>0\) and the radius is \(o(|p_y|)\). This proves contraction, including the limiting logarithmic equation. We have \(|U|\ge .99|p_y|\) after increasing \(X_m\). Consequently \(|\xi_h|^2\le T/.99\). The exact unit shift follows by the ratio argument of Chart102. In particular the logarithm of the ratio is small since \(|U'/U|=O(T)\) along the unit segment.

Use the moving frame \(P_h(\xi)\) of Chart102, defined by the same constant kernel directions and critical linear correction, for every \(m\). For one implicit step write
\[
 e(y)=\Psi_m(h,\xi_h(y),e(y+1)),\qquad
 F(y)=f_{m,h}(\xi_h(y))+P_h(\xi_h(y))e(y)
\]
with character exchange understood and the shifted argument obtained by the substitution. The analytic map \(\Psi_m(h,\xi,w)\) exists for three independently small inputs by the current implicit inverse at the origin. It satisfies \(\Psi_m(h,\xi,0)=O_m(|\xi|^{2m+1})\). For positive real mesh its derivative in \(w\) satisfies
\[
 \|\partial_w\Psi_m(h,\xi,w)\|
 \le 1+.51h+(19/4)|\xi|^2+
 C_m(|\xi|^3+h|\xi|+|w|).                                      \tag{A}
\]
Indeed at \(\xi=w=0\) the negative of this derivative is the diagonal matrix with eigenvalues \(e^{h/2},r e^{-h/2}\). Its change is bounded by \(.51h\) for small \(h\) by the physical slope bound. At \(h=w=0\) the derivative as a function of \(\xi\) agrees through quadratic order with the negative critical quotient of Infinity100, since the polynomial jets agree through degree 58 and the one-step correction begins at degree \(2m+1\). The determinant bounds there give \(1+(19/4)|\xi|^2\). Analyticity of the step bounds the remaining mixed difference by \(C_m h|\xi|\), at **fixed** \(\xi\). Varying \(w\) costs \(O_m(|w|)\). No estimate of \(\xi_h-\xi_0\) is used in (A).

Put \(\nu=m-1\) and use the pointwise radius \(E=d\phi^{-\nu}\). Since \(T\le1/x\) and \(E/T=\phi^{1-\nu}\), the gain in (A) on this ball is at most \(1+.6h+6T\), after increasing \(X_m\). The shifted radius divided by the current radius is \(e^{-h}(1+T\phi_h(1))^{-\nu}\), where \(\phi_h(1)=(1-e^{-h})/h\). Their product is at most \(1-.2h-2T\) for small \(h,T\ge0\) by the strictly stronger first derivatives at \((0,0)\). The free term divided by \(ET\) is bounded by \(C_m d^{m-3/2}\phi^{-1/2}\), hence below one. At fixed positive mesh this proves a uniform contraction in the weighted supremum norm. The solution is analytic as a locally uniform limit of its iterates. At zero mesh the product of the factors \(1-2/(x+j)\) tends to zero locally uniformly, so iteration from zero still converges, by comparing an iterate to any later iterate. This gives the same ball and uniqueness.

At zero mesh the solution agrees with the original critical transform. To see this, in the degree-\(2m\) frame the original solution has error \(O_m(x^{-20})\) by the degree-60 estimate and agreement of jets through degree 58. This need not belong to the sharper radius \(x^{-\nu}\). However the difference of the two corrections is transported with gain at most \(1+6/x\) by (A) on their joining segment. Its terminal \(O_m(x^{-20})\) bound tends to zero after this transport. Thus both solutions coincide.

At positive mesh, the shift by \(2\pi i/h\) exchanges the coordinates and the two solutions by uniqueness. The right germ in \(b=e^{-hy/2}\) is bounded and extends to \(b=0\). As \(x\to\infty\) the scalar equation gives \(U\to h^{-(1+h\sigma_m(h))}\), while \(E=O_h(|b|^2)\). The original series is consequently evaluated at argument \(\pm\tau_m b\) by triangular uniqueness, with
\[
 \tau_m=l_m(h) h^{(1+h\sigma_m(h))/2}.
\]
Taking the cubic term as in Part I gives \(l_m(h)^2=(1+h\sigma_m(h))/(2h t_3)\) for every \(m\). The two right solutions for \(m\) and 30 therefore differ by a translation in \(y\),
\[
 F_{m,h}(y)=F_{30,h}(y-\delta_m),\quad
 \delta_m=\frac2h\log\frac{l_m(h)}{l_{30}(h)}
                +(\sigma_m(h)-\sigma_{30}(h))\log h
          =O_m(h|\log h|).
\]
Indeed both scalars equal \(\rho\) at zero, so the log ratio of the linear coefficients is \(O_m(h^2)\). This translation identifies the physical regular branches and the stationary zero in the collar. In particular \(\Omega_{m,h}=\Omega_{30,h}+\delta_m\). It is important to retain the scale change when altering the truncation degree.

### 3. The Taylor recurrence and a cutoff proportional to \(1/h\)

Take \(m\ge\max(30,2P+6)\) and put \(a=m-1/2\). Work on a fixed bounded-height strip to the right of a sufficiently large \(X_m\). For \(|\tau|\le c_0/x\) solve the scaled coordinate equation of Part I with \(\sigma_m(\tau)\) replacing \(\rho_\tau\). Use the disk \(|u/x-1|\le.01\) and choose \(c_0\) sufficiently small, then \(X_m\) sufficiently large. The same Rouché argument applies. This is the physical branch for positive real \(\tau\) in these disks. Indeed \(p_y/x=1+O(c_0+1/x)\) for bounded heights and \(U-p_y=O_m(\log x)\), with \(u=e^{\tau y}U\). Use the analytic substitution for the child argument. Write
\[
 \Phi_\tau(y,w)=\Psi_m(\tau,\xi_\tau(y),w).
\]
Uniformly on this complex disk,
\[
 |\Phi_\tau(y,w)|\le C_m(x^{-a-1}+|w|)
\]
for small \(w\), since \(|\xi_\tau|=O(x^{-1/2})\). On the real range \(x\le N+2\), \(N=\lfloor\kappa/h\rfloor\), choose \(\kappa>0\) small depending on \(m\) and \(c_0\). Then for \(|w|=O_m(x^{-6})\) the gain is at most \(1+5/x\). Indeed \((19/4)/.99<4.8\), \(h\le2\kappa/x\) and the remaining terms of (A) are \(o_m(1/x)\). The same gain holds at \(\tau=0\) to infinity. For any such bound on \(w\), its implicit constant can be accommodated by increasing \(X_m\).

Let \(e_0\) be the exact limiting correction in this frame. Its bound improves to \(O_m(x^{-a})\) by summing the zero-input forcing \(O_m(x^{-a-1})\) with gain \(((x+j)/x)^5\). The original bound \(x^{-\nu}\) kills the transported terminal value as \(j\to\infty\). Define
\[
 A_y=\partial_w\Phi_0(y,e_0(y+1)),\qquad
 B_j(y)=[\tau^j]\Phi_\tau\left(y,\sum_{i<j}\tau^i e_i(y+1)\right),
 \qquad j\ge1 .
\]
In alternating character order, set
\[
 e_j(y)=\sum_{k\ge0} A_y\cdots A_{y+k-1} B_j(y+k)
 \qquad(1\le j<P).
\]
We claim \(e_j=O_m(x^{-a+2j})\). Assuming the bounds for smaller indices, the lower polynomial on \(|\tau|\le c_0/x\) has size \(O_m(x^{-a+j-1})\). Thus Cauchy gives \(B_j=O_m(x^{-a+2j-1})\), and the gain bound proves absolute and locally uniform convergence of the defining series with the claimed estimate. In this argument \(a-2j>5\). At order \(j\) the sole term beyond \(B_j\) in the implicit step is \(A_y e_j(y+1)\). This proves cancellation of the formal coefficients through \(P-1\) without assuming any differentiability of the exact solution in the mesh.

Write \(S(y,\tau)=\sum_{j<P}e_j(y)\tau^j\). Through \(x\le N+1\), choosing \(\kappa<c_0/4\), Cauchy applied to \(\Phi_\tau(y,S(y+1,\tau))\) gives
\[
 |\Phi_h(y,S(y+1,h))-S(y,h)|\le C_m h^P x^{-a+2P-1}.
\]
Both the polynomial and the actual correction on the terminal interval are small enough for (A). Indeed \(S=O_m(x^{-a+P-1})\), and the physical error is \(O_m(x^{-\nu})\) through \(N+2\) since \(hx\le2\kappa\) there. Comparing the two down to any fixed right seed, we obtain the explicit form of the bound
\[
 |e_h(y)-S(y,h)|\le C_m x^{-5}
 \left(N^{5-\nu}+N^{5-a+P-1}
   +h^P\sum_{j\ge0}(x+j)^{5-a+2P-1}\right)
 \qquad (X_m\le x\le N).
\]
The series converges since \(a-2P\ge5.5\). Both terminal terms are \(O_m(h^P)\), since \(5-\nu=6-m\) and \(5-a+P-1=4.5-m+P\). The estimate is uniform on each fixed right seed disk. This explains why increasing the truncation degree suffices to prove larger orders without any common infinite-degree convergence radius.

### 4. Fold and logarithmic terms to arbitrary order

The coordinate, frame and polynomial are analytic at the mesh origin on each fixed right disk. The expansion of the correction therefore gives the same order for the exact pair. Carry the finite Taylor polynomials with their \(O_m(h^P)\) errors down to the delayed collar disk by regular implicit inversions as in Part I. The translated degree-60 solution selects the nearby branch, since \(\delta_m\to0\) and the first-order convergence of the degree-60 solution is already established on compact regular disks. The nonzero determinant of the stationary system gives a polynomial through order \(P-1\) for \(\Omega_{m,h}\), with \(O_m(h^P)\) remainder. More explicitly, insert a trial polynomial in \(h\) for the stationary pair and correct its coefficients one at a time by the fixed inverse Jacobian. The perturbed system is uniformly invertible near that pair, so residual \(O_m(h^P)\) controls the error by the same order.

Finally,
\[
 \log\frac{R_\epsilon}{l\sqrt\epsilon}
 =\log\frac{l_m(h)}{l}+\tfrac12\log(h/\epsilon)
       +\tfrac12 h\sigma_m(h)\log h-\tfrac12 h\Omega_{m,h}.
\]
Only the third term needs a logarithm. The change \(h=-\log(1-\epsilon)\) is analytic and tangent to the identity, and \(\log h=-L+\log(h/\epsilon)\) has analytic second term. This proves the claim. If two choices of \(m\) give two lists of coefficients, take the first degree at which they differ. Dividing the difference by that power of \(\epsilon\) would force a nonzero affine polynomial in \(L\) to tend to zero, an impossibility. The expansion thus belongs to the physical radius. The proof allows the auxiliary folding coordinate to depend on the requested order.

For the choice \(P=12,\ m=30\), the existing chart of degree 60 has the same solution as the one constructed on the restricted right half-plane by its physical normalization. Its moving fold has a Taylor polynomial of degree 11 with \(O(h^{12})\) remainder. The procedure at arbitrary \(P\) concerns the physical quantities above and need not make this particular finite-degree coordinate analytic on a common complex disk of positive radius.

## IV. Finite extraction of every coefficient multiplying one logarithm

The coefficient of \(\epsilon^sL\) in the **logarithm** of the normalized radius has a finite recipe. No varying implicit inverse of a growing jet system is required to compute these particular coefficients. Choose the order \(P\ge s\) and a corresponding \(m\) from Part III. Only the coefficient of \(\epsilon^s\) in \(-h\sigma_m(h)/2\), after substituting \(h=-\log(1-\epsilon)\), is needed. The following identity determines the relevant scalar jets by using the raw odd center coefficients.

Write \(t_j\) for the original coefficients with \(t_1=1\), \(T_j(h)\) for the degree-\(2m\) polynomial center coefficients, and \(k=(1+h\sigma_m(h))/2\). Form the finite odd series
\[
 G_h(z)=\sum_{j=0}^{m-1}\frac{t_{2j+1}}{t_3^j}z^{2j+1}.
\]
This \(G_h\) is a new polynomial, distinct from the scalar divisor \(G\). The coefficients are analytic at zero mesh by the raw parity recurrence. Up to fixed degree, \(h^{\lfloor(n-1)/2\rfloor}\) times each raw coefficient is analytic inductively. At odd \(n>1\) the top product gives a factor \(h\) cancelling the simple zero of the divisor. The scaled cubic has positive constant term. Thus the raw ratios through order \(s\) can be obtained using the scalar rate through order \(s+1\), with the exact top factors removed before multiplication.

Use \(r=\sqrt{k/h}\,\xi\) and \(z=\sqrt{k/h}\,v\) temporarily as formal variables for a fixed positive mesh. Then
\[
 z=r(1+r^2/k)^{-k},\qquad
 [r^{2j+1}]G_h\big(r(1+r^2/k)^{-k}\big)
   =(h/k)^j\frac{T_{2j+1}(h)}{l_m(h)} \qquad (0\le j<m).       \tag{8}
\]
Indeed \(G_h(z)\) is the corresponding truncation of \(\sqrt{t_3}\,t_{\rm odd}(z/\sqrt{t_3})\), and \(z/\sqrt{t_3}=l_m(h)v\). Substitution into the polynomial center is valid through degree \(2m\) by triangularity. This proves (8) on the positive ray and hence as identities of analytic coefficients at its endpoint. The square roots need no analytic continuation in the parameter.

At \(h=0\), \(k=1/2\) and \(G_0(z)\) agrees through degree \(2m-1\) with \(z/\sqrt{1-2z^2}\) by inversion of (8). Treating \(k\) as independent, the derivative of the composed polynomial at \(h=0,\ k=1/2\) agrees to the same order with
\[
 r\{2r^2-(1+2r^2)\log(1+2r^2)\}.
\]
Its degree \(2s+1\) coefficient for \(2\le s<m\) is \((-1)^{s+1}2^s/(s(s-1))\), which is nonzero. In (8) take \(j=s\), then take the coefficient of \(h^s\). On the right only \(2^s T_{2s+1}(0)/l\) is needed. On the left, the new unknown \([h^{s-1}]\sigma_m(h)\) enters linearly with half the derivative just computed. All previous unknowns have already been determined, starting with \(\sigma_m(0)=\rho\). In this choice of \(m\), the critical coefficient required is strictly below the final prescribed odd degree. It is obtained from the critical triangular identities alone. The radius coefficients involving the regular part of the fold require separate information.

### A third-order example and a second check

Write \(\sigma_m(h)=\rho+\rho'_0 h+\sigma_2 h^2+O(h^3)\) and \(\beta(h)=T_5(h)/l_m(h)\). The fifth-degree identity in Part I gives
\[
 \sigma_2=[h^3]Q_5+2\rho\rho'_0-\rho^3-4\beta'(0)+8\rho\beta(0),
 \quad Q_5=t_5/t_3^2.
\]
For a second check put \(Q_7=t_7/t_3^3\). Inverting the same odd coordinate through degree seven gives
\[
 Q_7-5Q_5=-13/3-1/k+1/(3k^2)+h^3 T_7(h)/(k^3l_m(h)).
\]
For instance the degree-seven term of \(\xi(v)\) is \(k(7k-1)(7k-2)/(6h^3)\), and the fifth polynomial term contributes \(5h^2\beta/k^2\) to \(Q_7\). Subtracting \(5Q_5\) removes that varying term exactly. Thus
\[
 \sigma_2=-\frac32[h^3](Q_7-5Q_5)+6\rho\rho'_0-5\rho^3+12T_7(0)/l .
\]
The last expression needs no matrix response. The degree-60 approximation suffices at this order. [psecond103.py](../computations/psecond103.py) extends the raw calculation of V through degree seven with order-five series precision (powers zero through four), using the power through four in the rate and odd divisor and through three in the ratios. The fifth formula uses the matrix response for \(\beta'(0)\). The seventh uses only critical polynomial inputs and the scaled raw coefficients. The inclusions overlap, and the latter gives
\[
\begin{aligned}
 |\sigma_2-5.8055718683271917200|&<10^{-19},\\
 \left|[\epsilon^3L]\log\frac{R_\epsilon}{l\sqrt\epsilon}
             +2.50167242621287056263043\right|&<10^{-23}.
\end{aligned}
\]
Indeed \(h^2=\epsilon^2+\epsilon^3+O(\epsilon^4)\), so the second line uses \(-(\rho/3+\rho'_0+\sigma_2)/2\). A coefficient in the normalized radius itself would also require products of lower-order terms on exponentiating.
