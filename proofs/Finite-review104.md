# Theorem 95 under stress and the analytic multiplier behind its logarithms

Working review. References **T**, **O**, **R** and **C** give source lines, counting blanks, in [Expansion103.tex](../paper/Expansion103.tex), [Orders103.md](Orders103.md), [rawlog103.py](../computations/rawlog103.py) and [Chart102.md](Chart102.md).

**Verdict.** I found no failure in Theorem 95 under its inherited analytic inputs. The proof needs both a polynomial of sufficiently high degree and a choice of the mesh disk constant depending on that degree. The all-orders result is a real Poincaré expansion. A stronger conclusion holds for the generating function of the \(A_n\) alone. Part V proves its convergence by identifying it with the multiplier of a small two-cycle. No analyticity of the full expansion is deduced.

## I. Building the family of charts

**T 90–102, O 5–21.** Fix the integer \(J\) before choosing \(m\). There are \(4m\) polynomial coefficients, two fixed center coefficients, and one free scalar, for \(4m-1\) unknowns. Of the \(4m\) equations keep \(4m-1\). The parameter curve is analytic by the simple scalar root in §321 (or the Jacobian test in R 29–30). On this curve the missing row follows identically from the rank-one degree-one system. Dropping that row in arbitrary independent parameters would be invalid for the later defect estimate.

At the critical point the first odd equation solves for the odd width because \(M_{11}(-1)=2\chi\ne0\). Even pairs use the invertible \(M(1)\). For each odd output project away the unknown pair of that degree by the left kernel. By [§§355–356](../paper/Transition99.tex) lines 77–97, the cubic projection fixes the positive linear center \(l\) with scalar derivative proportional to \(1/2-3Wl^2=-1\). The cubic center itself is fixed to zero. The quintic projection fixes \(\rho\). Indeed the critical substitution has expansion
\[
 X=-\xi+\tfrac12\xi^3+(\tfrac12\sigma-\tfrac38)\xi^5+O(\xi^7).
\]
Earlier degrees do not depend on \(\sigma\), so its quintic column is one half of the delayed linear block on the linear vector. The left-kernel pairing is nonzero since the determinant of the pencil has a simple zero at \(-1\). For odd \(n=5,\dots,2m-3\) the \(n+2\) projection acts on \(T_n\) by the pivot \(-M_{21}(-1)D_-(n-3)/2\). Varying \(T_n\) propagates through the corresponding odd width and the next even pair. The only possible nonlinear term at that weight has derivative \(3D_-Wl^2\). A further shift or a higher weight would miss degree \(n+2\). This argument is independent of the degree 210 used in the numerical example in §356. The next would-be pivot, on \(T_{2m-1}\), needs degree \(2m+1\), hence the fixed last odd center. Its critical value can always be formed by one more formal projection. At the top, the odd first row and last even pair remain invertible. This yields a finite implicit system with nonsingular Jacobian and compatible critical lower coefficients. It says nothing about a radius uniform in \(m\).

**T 104–110, O 23–32.** The one-step derivative in max row norm is the *negative* framed current inverse times the delayed block. Its value at \(w=0\) uses the actual current solution of the single step. This differs from the polynomial by \(O_m(\xi^{2m+1})\) by the exact low residual cancellation and uniform local inversion. The three Taylor coefficients through order two at criticality therefore agree with those in [Infinity100.md](Infinity100.md) lines 67–112. There the bound \(19/4\) follows before rounding up to 5, using the two determinant tests and the vanishing of the first row of the first derivative. Merely bounding the derivative matrix deviation by \(O(|\xi|)\) would give no useful power bound on the gain product.

At \(\xi=w=0\), the eigenvalues in C 52–57 give the diagonal entries \(-e^{h/2},-r(h)e^{-h/2}\). The second entry changes at initial speed below .2 since \(4r(0)|\alpha'(0)|+r(0)/2<.2\). The first speed has modulus \(1/2\), so \(.51h\) suffices on a small positive interval. Subtracting the constant matrix change before estimating the rest gives the mixed \(O_m(h|\xi|)\) for \(w=0\). The \(O_m(\|w\|)\) term is uniform on a smaller polydisk. The complex estimate needs only \(C_m|h|\).

## II. The infinite solution and comparison of scales

**T 113–119, O 34–45.** For \(x=\Re y\ge X_m\) and small real mesh, \(p=(1-e^{-hy})/h\) has real part at least \(\phi_h(X_m)\ge X_m/2\). The large-\(|p|\) contraction of C 99 applies for all heights since \(\sigma_m\) remains near \(\rho\). The logarithm disk is off the negative real ray, even when the imaginary part is large. Taking \(X_m\) sufficiently large makes the relative error \(3\log(2|p|)/|p|\) as small as needed. This gives \(|\xi|^2\le1.01\,T\), where \(T=d/\phi_h(x)=h/(e^{hx}-1)\le1/x\). The half-exponential carries the sign across a period. The ratio logarithm and the one-step substitution are those of C 112–120. The limiting definitions at zero mesh agree.

Let \(\nu=m-1\) and \(E=d\phi_h(x)^{-\nu}\). In the step derivative, \((19/4)1.01<4.8\), and \(E(x+1)\le E(x)=T\phi_h(x)^{1-\nu}\). The higher terms are absorbed by \(1+.6h+6T\) for fixed \(m\). The exact ratio of the radii is \(e^{-h}(1+T\phi_h(1))^{-\nu}\). The normalized gain has derivatives \(-.4,6-\nu\) at the origin, strictly below \(-.2,-2\) respectively. Continuity of both derivatives proves the desired inequality throughout a sufficiently small closed positive quadrant. The free error over \(ET\) is at most
\[
 C_m T^{m+1/2}/(ET)=C_m d^{m-3/2}\phi_h(x)^{-1/2}
\]
with the \(1.01\) power absorbed in the constant. Fixing \(m\) first makes it less than one. Thus there is room in the ball. The contraction gap may shrink with \(h\). At zero, compare two iterates of indices \(k\) and \(k+p\) after the first \(k\) common steps. Their scaled difference is bounded by \(2\prod_{j<k}(1-2/(x+j))\) for every \(p\). This tends locally uniformly to zero, yielding an analytic limit. To identify the critical solution already in use, its correction relative to this longer polynomial is \(O_m(x^{-20})\) by agreement through degree 60. This correction need not lie in the new ball. The derivative estimate \(1+6/x\) remains valid along its segment to the new correction for large \(x\). Transport over \(k\) steps costs at most \(((x+k)/x)^6\), killing the discrepancy at infinity.

**T 121–135, O 47–57.** For \(h>0\) the unique solution respects exchange under \(2\pi i/h\) and has full period \(4\pi i/h\). As \(b=e^{-hy/2}\to0\), the root \(U\to h^{-(1+h\sigma_m)}\) by C 83–85. The correction is \(O_h(|b|^2)\). Removability and the first coefficient thus give the physical scale \(\tau_m=l_m h^{(1+h\sigma_m)/2}\). For fixed \(h\), the two characteristic roots are \(-\mu,-1/(r\mu)\). No \((-\mu)^j\) with \(j\ge2\) equals either root. Consequently the physical series is unique after fixing the linear coefficient. Applying this again to the transformed polynomial with vanishing residual through \(2m\) proves *exact* agreement at those degrees. The correction bound alone would not suffice.

Put \(v=h^{(1+h\sigma_m)/2}b\), \(\beta_m=(1+h\sigma_m)/2\). On the positive right germ [Shift102.md](Shift102.md) lines 34–53 give \(v=\xi(1+\xi^2/h)^{-\beta_m}\). Comparing cubics in \(t(l_m v)\) gives \(t_3=\beta_m/(h l_m^2)\). Thus \(2\log(l_m/l_{30})=\log(\beta_m/\beta_{30})=O_m(h^2)\). The sign of the translation follows from \(e^{h\delta_m/2}=\tau_m/\tau_{30}\). It is \(\Omega_{m,h}=\Omega_{30,h}+\delta_m\) and \(\delta_m=O_m(h|\log h|)\). The translated branch is close enough to select the same limiting root. Taylor expansion of this translation without further estimates would be unjustified.

## III. Shrinking parameter disks and the moving endpoint

**T 138–139, O 59–75.** In the coordinate equation, take \(u=x_j U_*,\ z=\tau x_j\). After dividing by \(x_j\) the main term is \(\log(1+z U_*)/z-1\), equal to \(U_*-1+O(\kappa)\). All other terms including the bounded imaginary height cost \(O_m((1+\log x_j)/x_j)\) on the small circle. Choose \(\kappa\) sufficiently small, then a sufficiently distant seed. Rouché gives one simple root in \(|U_*-1|<.01\), hence \(|\xi|^2\le(1/.99)/x_j<1.02/x_j\). The root is analytic in the parameters including at zero. The radius using \(\Re y\) is only an estimate. For holomorphic dependence on the seed use the largest real part throughout the fixed seed disk for radii and the smallest for power bounds. Strict slack and the positive real branch, followed by analytic continuation, give consistent choices on overlaps. In particular \(u=e^{\tau(y+j)}U\) on the real mesh, with \(e^{\tau(y+j)}=1+O(\kappa)\) and \(U/x_j=1+O(\kappa)+O_m(\log x_j/x_j)\).

The derivative contribution \(C_m|\tau|\) costs \(C_m\kappa/x_j\). A possibly smaller \(\kappa\) makes the total \(\le1+7/x_j\). The input radius \(2^\nu(x_j+1)^{-\nu}\) is small after increasing the starting \(x\). Bernoulli gives a ratio bound \((x_j+7)/(x_j+9)\), leaving room for the relative free term \(O_m(x_j^{-3/2})\). For real \(hx_j\le\kappa\) the infinite correction is inside the same ball since \(\phi_h(x_j)\ge x_j/2\).

**T 141–145, O 77–81.** At parameter radius \(\kappa/x_j\), the steps numbered \(0,\ldots,j\) all exist. The last step uses \(X(\xi_j)\) by local analytic substitution, so an auxiliary root at index \(j+1\) on that disk is unnecessary. Only the terminal input changes between \(D_j\) and \(D_{j+1}\). The entire segment of terminal inputs lies in the ball and the intermediate balls are convex. Multiplying the gains uses \(1+7/x_k\le(1+1/x_k)^7\) at each of the first \(j\) steps, telescoping to \((x_j/x_0)^7\). Thus \(\|\Delta_j\|\le C_m x_j^{13/2-m}\). Cauchy at index \(i\) adds a factor \((x_j/\kappa)^i\). Even at \(i=J\) the resulting exponent is at most \(-7/2\). Absolute locally uniform summability gives holomorphic coefficient functions on the seed.

**T 147–152, O 83–92.** With \(N=\lfloor\kappa/(4h)\rfloor\), one has \(x_N\asymp h^{-1}\) and \(hx_N\le\kappa/2\) uniformly on a fixed seed for small enough \(h>0\). The three error powers have different origins.

* The exact input at the terminal point costs \(O_m(x_N^{-\nu})\). Paying the gain \(O_m(x_N^7)\) leaves \(O_m(h^{m-8})\).
* The Taylor error of each increment is bounded by \(2C_m x_j^{13/2-m}(h x_j/\kappa)^{J+1}\) for \(j<N\). The power of \(x_j\) is at most \(-5/2\), so the sum is \(O_{m,J}(h^{J+1})\).
* The omitted coefficients of degree \(i\) cost at most \(C_{m,J}h^i x_N^{15/2-m+i}\) after summation, of order \(h^{m-15/2}\). Here the power \(h^i\) must be included.

Thus \(m\ge J+10\) has slack. In fact all these estimates still hold with the requisite error for \(m\ge\max(30,J+9)\). At \(m=J+8\), the bound on the terminal discrepancy alone would lose a power. No fixed disk of analyticity for the infinite iteration is needed.

**T 154–160, O 94–106.** One may center the right seed at the delayed collar center plus a sufficiently large integer with the appropriate parity. Only finitely many backward steps are needed for each \(m\). Beyond the old network the current inverse is bounded by the right-hand frame estimates. On the remaining steps use [Contour100.md](Contour100.md) lines 45–67 and [Inversion102.md](Inversion102.md) lines 5–17. On fixed smaller disks, regular local inverses preserve each remainder by local boundedness of derivatives, and Cauchy preserves it for the required spatial derivatives. Branch selection uses the translated solution and compact convergence from Theorem 93. The last regular step reaches the delayed collar, not the colliding roots.

At the collision use the stationary system, with variables ordered \((y,T)\). Its derivative determinant is \(F_yF_{TT}\ne0\). In a sufficiently small fixed convex neighborhood the Jacobians, preconditioned by the inverse limiting Jacobian, are uniformly within \(1/2\) of the identity. Integration on the segment then bounds the distance from a polynomial trial pair to the actual root by twice the norm of its preconditioned residual. This supplies the inverse estimate even for a vector system, where pointwise nonsingularity alone would not suffice. Recursive solution of the coefficients against the fixed Jacobian gives the claimed error. In the exact radius formula the only explicit logarithm singular at zero is in \(h\sigma_m\log h/2\). The analytic ratio \(h/\epsilon\) tends to one. A first different coefficient at order \(n\) would yield a nonzero affine polynomial in \(L\) tending to zero after division by \(\epsilon^n\), impossible. Exponentiating a term \(O(\epsilon L)\) through \(J\) gives the stated remainder. The sole source of \(L^n\) at degree \(n\) is the \(n\)-fold power of \(-\rho\epsilon L/2\), nonzero by the earlier estimate on \(\rho\).

## IV. Finite extraction and implementation

**T 163–177, O 108–124.** Put \(p_i=\lfloor(i-1)/2\rfloor\) for \(i\ge1\). For positive inputs \(i,j\), \(p_{i+j}-p_i-p_j\) is zero for two odds and one otherwise. In particular both forcing rows of an odd output above one carry at least one power of \(\epsilon\). This includes higher products by grouping them as binary products. The determinant at \(x=(-\mu)^{2k+1}\) has one simple zero since
\[
 x+\mu=\mu(1-(1-\epsilon)^k)=k\epsilon+O(\epsilon^2),\qquad k\ge1,
\]
and the other factor is nonzero. At even outputs it is a unit. Since \(\epsilon t_3\to W>0\), the normalized ratios \(U_k\) are analytic. For \(h>0\), \(z=\sqrt{\beta_m/h}\,\xi\) gives \(l_m v=W_{\beta_m}(z)/\sqrt{t_3}\). The linear factor in the multiplied center is \(\sqrt{t_3}l_m\sqrt{h/\beta_m}=1\). Extracting the odd powers yields exactly (4) of O. The substitution is odd, so the even coefficients of the center cannot contaminate the relation. All identities pass to zero by finite analytic coefficients, without continuing any singular square roots through zero.

**T 178–184, O 124–131.** The linear and cubic coefficients of \(G_\epsilon\) are both one. Thus the composed cubic vanishes identically in \(\beta\). At zero, \(G_0\) inverts \(W_{1/2}\) through degree \(2m-1\). Differentiating the inverse relation in the argument and multiplying by \(\partial_\beta W\) is valid to this degree, since the factor \(\partial_\beta W\) vanishes through degree four. At fixed \(G_0\) the derivative is
\[
 \frac{\partial_\beta W_{1/2}(z)}{W_{1/2}'(z)}
 = z\{2z^2-(1+2z^2)\log(1+2z^2)\}.
\]
For \(j\ge2\) the two logarithm terms give \((-1)^{j+1}2^j/(j(j-1))\), in particular \(-2\) at \(j=2\). A new coefficient of \(\beta_m\) at degree \(n\ge1\) enters linearly with this pivot. At \(j=n+1\) the right side of (4) vanishes through degree \(n\), whereas choosing \(j=n\) would introduce the critical chart coefficient at that order. Since \(j<m\), the finite procedure really does stop at physical degree \(2n+3\). The \(\log h\) to \(L\) conversion changes the sign. In particular \(A_1=-\rho/2\).

**T 186–187, O 133–143, R 1–41.** The code executes the fixed prefix of [drift99.py](../computations/drift99.py) lines 1–81, changing precision and bisection count only. The root bracket for \(\tanh(2\alpha)-\alpha\) and each midpoint are certified by strict interval signs. Only the resulting critical \(\alpha\) is needed by R. Writing \(g=\cosh\alpha,\ b=\sinh\alpha,\ d=\alpha g-b\), differentiation of the two equations with the second multiplied by \(\alpha^2\) gives the first row \(p=2+\chi+x(2-\chi),q=x-1\) and second row
\[
 u=(1-rx)(\alpha b+(2+\chi)d)-4d,\qquad
 v=(1-rx)(\alpha g+(2+\chi)\alpha b-b)-4\alpha b.
\]
These agree with R 19–24. The determinant derivative in R 29 is at *fixed* \(x=-1\). Only the unknown scalar coefficient at the next order uses it. The residual at each pass already includes the varying \(z=-\sqrt{1-\epsilon}\). Inclusion of zero is a check, while exact cancellation follows by the scalar recursion. The linear start \((A_1,T_1)=(-q/p,1)\) has \(p(0)=2\chi\ne0\).

**R 42–77.** For \(E_\pm=\exp(\alpha(t\pm(1+a)))\), differentiating in the argument and comparing coefficients gives the convolution weights \(i/n\) in R 48. The constant slot receives no rescaling. The recurrence for \(F=(E_+-E_-)/(2(1+a))\) subtracts \(a_n b\) separately and then the positive-degree convolution. For the forcing set both current unknowns to zero *before* computing those entries. The two nonlinear products are \(a t\) in row one and \(t F\) in row two. They differ. The resulting solve is \((q e-v d,\ u d-p e)/(p v-q u)\) with \(d,e\) here denoting the two residual forcings. At odd output the known exact zeros of the three constants justify stripping the first coefficients irrespective of their ball widths. This costs one series order at most. There are \(N+1\) odd outputs \(3,\ldots,2N+3\), leaving at least \(N+3\) coefficients from \(2N+4\). At \(N=24\) the smallest observed precision of the raw ratios was 27.

**R 78–110.** The product in R 82–83 is the binomial expansion of \((1+z^2/\beta)^{-(2k+1)\beta}\) at power \(z^{2(j-k)}\). It includes the \(k=0\) slot. Resetting the series capacity to \(N+1\) is sufficient since only unit series are divided here. No unknown coefficient at a higher order can influence the pivot equation. Both loops use the same raw series method, so their agreement is an internal check. Strict signs and radius checks are on the actual Arb balls. Intervals rendered at 34 digits in the transcript can be much wider than those balls.

**Additional independent substitution check.** For the same rigorous raw data I checked all \(324\) relations \([\epsilon^i]Q_j=0\) with \(2\le j\le25,\ 0\le i<j\) by reversing the substitution through Lagrange inversion. If \(Q_0=1,Q_1=0\), the inverse relation is
\[
 U_k=\sum_{j=0}^k Q_j\,\frac{2j+1}{2k+1}
       \binom{(2k+1)\beta}{k-j}\beta^{-(k-j)} .
\]
Indeed \(V=W_\beta^{-1}\) satisfies \(V=w(1+V^2/\beta)^\beta\), and \(G_\epsilon=\sum Q_j V^{2j+1}\) through the required degree. For each row \(k\), put \(M=2k+1\), \(C_0=1\), \(C_p=C_{p-1}(M-(p-1)/\beta)/p\). Recover \(Q_k\) by subtracting the terms \(Q_{k-p}(M-2p)C_p/M\) for \(1\le p\le k\) from \(U_k\). All 324 zero enclosures had radius below \(10^{-80}\). I also differentiated this recurrence at \(\beta=1/2\) with \(U_k\) fixed, using exact rationals, and recovered all 24 pivots. In the \(C_p\) update the derivative of the multiplier is \(4(p-1)/p\). This challenges the composition algebra and truncation. It shares the physical raw input and does not independently establish the analytic continuation.

## V. A convergent generating function for the single logarithms

Here is a different way to read the coefficients of Theorem 95. It also proves that the coefficients are bounded by a geometric sequence. Use the forward argument shift. The inverse direction would change the sign of the logarithm of the multiplier.

Write \(\mathcal C_h,\mathcal B_h\) for the two constant-subtracted blocks in [Infinity100.md](Infinity100.md), with rate on the physical analytic curve. The local forward map
\[
 P_h=\mathcal B_h^{-1}\circ(-\mathcal C_h)
\]
is holomorphic near zero since \(\det \mathcal B'_0(0)\) is the nonzero leading coefficient of the matrix-pencil determinant in §353. Both derivatives are invertible. The eigenvalues of \(DP_h(0)\) are \(-\mu\) and \(-1/(r\mu)\). Denote by \(\Lambda(h)\) the eigenvalue near one of \(D(P_h^2)\) at the small nontrivial two-cycle constructed below, using either point. Then \(\Lambda\) is analytic, \(\Lambda(0)=1,\ \Lambda'(0)=2\), and, with the logarithm vanishing at one,
\[
 \boxed{\displaystyle
 \sum_{n\ge1} A_n\epsilon^n
   =\frac12-\frac{h}{\log\Lambda(h)},\qquad h=-\log(1-\epsilon).}
\]
The quotient has a removable singularity. The series here converges locally. The coefficients \(B_n\) are outside this assertion.

### 1. Existence and isolation of the small cycle

Use \(\theta^2=-h\). Let \(f_m\) be the finite polynomial pair of Part I at its varying mesh, ordered as width and center. Its exact cancellation implies
\[
 P_h(f_m(\xi))-f_m(X_h(\xi))=\xi^{2m+1}E_m(h,\xi)
\]
for a holomorphic \(E_m\) near the origin by local inversion. This is a joint statement before putting \(\xi=\pm\theta\). In C 12–14 the factor \(q+h\) vanishes at these arguments. Thus \(X_h(\pm\theta)=\mp\theta\), and the points \(p_\pm=f_m(\pm\theta)\) solve the cycle equations up to \(O_m(\theta^{2m+1})\). They need not be values of any convergent infinite chart.

For exact equations write the candidate points as \(u+v,u-v\) and use
\[
 R_\pm=\mathcal C_h(u\pm v)+\mathcal B_h(u\mp v),\qquad
 R_e=(R_++R_-)/2,\quad R_o=(R_+-R_-)/2 .
\]
For \(s=v_{\rm center}\), solve both equations of \(R_e\) and the first of \(R_o\) for \(u\) and \(v_{\rm width}\) as functions of \(h,s\). The diagonal blocks at zero are \(M(1)\) and \(M_{11}(-1)\), with mixed blocks zero. They are invertible. Under \(s\mapsto-s\), \(u\) is even and \(v_{\rm width}\) is odd by uniqueness. The remaining scalar equation is \(sH(h,s^2)=0\) with analytic \(H\). On the zero branch \(u=v=0\), hence
\[
 H(h,0)=\frac{\det M_h(-1)}{(M_h(-1))_{11}} .
\]
This follows by taking the Schur complement of the odd first row. In particular \(H(0,0)=0\) and \(H_h(0,0)\ne0\) because \(-\mu=-e^{-h/2}\) crosses \(-1\) simply and the other root is distinct.

Let \(s_m\) be the half-difference of the two approximate centers. It is \(l\theta+O_m(\theta^3)\). Correcting the first three equations at this fixed \(s_m\) costs \(O_m(\theta^{2m+1})\) by the uniformly invertible system. The last residual has the same order, so
\[
 H(-\theta^2,s_m^2)=O_m(\theta^{2m}).
\]
Its quadratic term gives \(H_2(0,0)l^2=H_h(0,0)\), where \(H_2\) differentiates in the second argument. Thus \(H(h,g(h))=0\) has a unique small analytic branch, with \(g(h)=-l^2 h+O(h^2)\). The two ordered choices of the nonzero cycle correspond to
\(s=\pm\theta\sqrt{g(-\theta^2)/\theta^2}\), taking the square root near \(l\). There is no second nearby nontrivial cycle. For the positive linear choice \(s_*\) one has \(s_*^2-s_m^2=O_m(\theta^{2m})\), so
\[
 s_*-s_m=O_m(\theta^{2m-1}),\qquad
 p_\pm^*-p_\pm=O_m(\theta^{2m-1})
\]
for the exact ordered pair. The two powers lost from the original residual come from the odd scalar factor and the square-root comparison. On the physical ray the cycle generally has complex points, which is harmless for this local identity.

### 2. Transfer to the multiplier

At \(\xi^2=-h\), \(d_0=1,\ 1+hD=\exp(h/(1+h\sigma_m))\) by C 10–14. Differentiating \(X=-\xi d_0^{-1/2}\) at fixed \(h\) gives
\[
 X_h'(\pm\theta)=-1-hD=-\exp\!\left(\frac{h}{1+h\sigma_m(h)}\right).
\]
Differentiate the *joint* chart identity above in \(\xi\) before evaluating at either point. The new errors are \(O_m(\theta^{2m})\). Multiplying the two bounded derivatives and replacing the approximate orbit by the exact one gives
\[
 D(P_h^2)(p_+^*)\,f_m'(\theta)=
   \exp\!\left(\frac{2h}{1+h\sigma_m(h)}\right) f_m'(\theta)
       +O_m(\theta^{2m-1}).
\]
The product order is \(DP_h(p_-^*)DP_h(p_+^*)\). The partner point yields the reversed product, similar by invertibility. At zero the eigenvalues \(1,r(0)^{-2}\) are distinct, and \(f_m'(0)\) at criticality is a nonzero right eigenvector for one. Pair with a locally analytic left eigenvector of the simple eigenvalue near one. The pairing stays bounded away from zero. That eigenvalue is even in \(\theta\), since changing its sign swaps the cycle points. Hence it descends to an analytic function of \(h\). The displayed scalar error improves by one order by evenness, giving
\[
 \Lambda(h)=\exp\!\left(\frac{2h}{1+h\sigma_m(h)}\right)+O_m(h^m),\qquad
 \frac{h}{\log\Lambda(h)}=\frac{1+h\sigma_m(h)}2+O_m(h^{m-1}).
\]
This proves the asserted derivative, including its sign. Applying Theorem 95 for arbitrary fixed \(J\) with \(m\ge J+10\) identifies the first \(J\) coefficients of the boxed function. The right-hand function is analytic because it comes from the isolated cycle and the simple eigenvalue, both independent of \(m\). This justifies convergence without any common bound for the growing jet systems. In particular a Cauchy bound of the form \(|A_n|\le C q^n\) follows for some finite positive \(C,q\). Convergence alone does not imply any infinite pattern of signs.

### 3. Explicit reduction for computations

The first equations of the cycle imply the widths are \(a,-a\) and the centers \(t_\pm=\chi-b\pm b a\) for a common \(b\) near \(\chi\). Indeed the sum cancels both products and the difference gives \((1+a)(t_+-\chi)=(1-a)(t_--\chi)\). Define
\[
 S_\pm=e^{\pm\alpha ba}\frac{\sinh(\alpha(1\pm a))}{1\pm a},\qquad
 Y_\pm=(1\pm a)\coth(\alpha(1\pm a))+b(1\mp a).
\]
The second equations become
\[
 (Y_\pm-2)S_\pm=r(Y_\mp+2)S_\mp,\qquad
 Y_\pm S_\pm=2\coth(4\alpha) S_\pm+2\operatorname{csch}(4\alpha)S_\mp .
\]
These are equivalent pairs, the latter obtained by inverting the linear coupling of \(Y_\pm S_\pm\). The omitted common factor is \(e^{\alpha(\chi-b)}\). Taking a half-sum and a half-difference divided by \(a\) makes a system in \(b,a^2\). It removes the spurious zero cycle. The width and center odd coordinates are related by \(s=ba\), a valid local change since \(b(0)=\chi_c>0\). To use an inverse-step Jacobian instead, replace \(\Lambda\) by the reciprocal of its eigenvalue near one throughout the boxed identity.
