# Extended signs and finite observations

Independent review of [Onset114.tex](../paper/Onset114.tex), lines 5–79, [prefix114.py](../computations/prefix114.py) and the numerical part of lines 82–106, [slope114.py](../computations/slope114.py). Read the estimates for the moving analytic return separately. This review distinguishes the calibrated *finite* observations from their identification with the asymptotic slope. I find no change needed to the stated ranges in Theorem 141 or the numerical tests in Theorem 142, subject to their cited analytic inputs. The prefix argument gives no approximation guarantee at order 229.

## 1. The finite chart underlying both computations

**prefix114, lines 7–20, 62–71 and 212–219.** Use the quotient by \(\epsilon^{K+1}\), scale \(\epsilon=r z\), and take the sum of absolute coefficients in \(z\). This is a Banach algebra. Use maxima for vectors and maximum absolute row sums for matrices. The norm functions return upper endpoints, and the matrix products are formed with signs before the bound. Trailing zeros may be omitted by the series representation. Series precision, checked before projection or norm, is the relevant order. The trial decimals define a candidate position. In particular the \(K+1\) lines of trial data enter *before* division of \(2(\log(\ell/\ell_0)+b\log(h/\epsilon)-B^{\rm trial})\) by \(h\). Reading the decimal strings again when reversing this operation is safe by inclusion. With \(N=2450\) the first step is odd. A change in the parity of \(N\) would require another pairing convention.

**Lines 21–61.** The literal excerpt from [rawlog103.py](../computations/rawlog103.py) uses the nonzero rate Jacobian and the scaled convolution. With \(d_i=\lfloor(i-1)/2\rfloor\), \(d_n-d_i-d_{n-i}\) is zero for \(n\) even and \(i\) odd, one otherwise. At odd \(n>1\) one removes a mesh power from both right sides and the determinant. The determinant has a simple zero. The degree-\(n\) right sides, after changing the sign, give the two Cramer numerators \(qe-vd,ud-pe\) in the notation there. In the [cycle104](../computations/cycle104.py) excerpt the auxiliary variable satisfies \(s^2=Z=-\epsilon\), so the even coefficient of order \(2i\) acquires sign \((-1)^i\). The reversal uses exact vanishing at the bracketed rate, and the logarithms of \(1+Z\) and the multiplier are both stripped by two auxiliary powers. This uses the nontrivial cycle and the root with constant multiplier one. The multiplier quotient, its constant \(1/2\), the exact removable divisions and the chart normalization use [Cycle104](Cycle104.md) and [Identity-review105](Identity-review105.md), Part IV. An interval containing zero would be insufficient evidence of exact divisibility by itself.

For each base degree \(i\), the factor in slot \(i+2k\) before stripping is
\[
 \ell^i { -i b\choose k}(h/\epsilon)^{-k}.
\]
The ratio between consecutive factors gives line 55. The cubic center used by the square root is already scaled by \(\epsilon\). The raw loop ends at \(2N_{\rm raw}+3\), inclusive. The slot budget is as follows. The last column is the multiplier precision left after the largest chart division.

| Use | Raw index | Raw slots | Odd divisions | Multiplier index | Auxiliary slots | Remaining mesh slots |
|---|---:|---:|---:|---:|---:|---:|
| Prefix 199 | 98 | 235 | 99 | 127 | 258 | 29 |
| Slope 159 via prefix113 | 78 | 172 | 79 | 84 | 172 | 6 |

The two computations retain 25 and 2 mesh coefficients respectively. The larger auxiliary precision also covers the stripping of the multiplier logarithm. Both use the same gauge. The critical rate brackets have different working precisions.

## 2. Infinite transfer and real identification

**Onset114, lines 5–29 and prefix114, lines 93–111, 138–155.** The Horner expression includes the term \((-hu)^K/(K+1)\), needed after division by \(h\). The exact derivative of the time expression is \((1-\sigma/u)/(1+hu)\). In particular
\[
 s_y=-\frac{s(1+hu)}{2(u-\sigma)}.
\]
A residual below \(10^{-210}\) makes the proposed \(u\) the exact root at a position shifted by at most this amount. This argument uses the tested large-root ball. The sign is positive at the even seed. The four relevant bounds are \(Nr\|h/\epsilon\|<.00015\), \(\|\alpha-\operatorname{mid}\alpha_0\|<2r\), \(\|\sigma\|<2\), \(\|y_0\|<2\). At the radius \(a_j=rN/j\), the latter bound leaves space for a fixed position disk. The first two contract proportionally to \(N/j\) for \(h\) and the positive-degree part of \(\alpha\). For the rate one uses the sum of the **positive-degree** coefficient norms, bounded by the tested norm, and the exact critical value separately.

On \(\|u-j\|\le.02j\) the fixed point derivative has norm below .002. Indeed \(\|hu\|\le.000153\), \(\|u^{-1}\|\le1/(.98j)\). The two small log corrections sum to less than .022. The center term \(3+2(\log j+.022)+.001j\) fits in \(.02j\) from \(j=2450\) onward. For the signed unit shift, the factor \(D=(1+\sigma\log w)/(1+h\sigma)\) gives \(w=1+(h+s^2)D\operatorname{exprel}(hD)\). Its derivative as a fixed point map is \((h+s^2)D'e^{hD}\). The .2 disk for \(s\) and .1 disk about one for \(w\) give increment below .049 and gain below .09. Thus both chart arguments stay within .22. At a common site the shifted and independently solved coordinates have the same constant root, hence the same triangular solution. This does not remove the cost of reembedding a delayed error between two radii.

The two absolute sums checked in lines 108–110 give the chart bound at .23 and the positive-mesh-degree variation at .04. Combining the degree-199 residual cancellation with the \(10^5\) row bound on .2 gives \(2\cdot10^5(5.1/\sqrt j)^{200}\) by Cauchy. For the signed linear transfer, use the critical matrix certificate of [Infinity100](Infinity100.md) on .2, then [InfinityCheck114](InfinityCheck114.md), Parts 1–2. Critical cancellation is in the first row of \(\operatorname{adj}(Q)V-\det(Q)I\). With \(\|Q^{-1}\|<2.5\), the row estimate gives \(1+5\|s\|^2\), hence \(1+5.21/j\). Taking absolute values before the cancellation would lose this estimate.

As a check on constants, the small-argument ratio perturbation is bounded by
\[
 \frac{.000151+ (4\cdot1.041\cdot1.051+.001)/j}{1-2.1/j}\frac1j<.0023/j.
\]
This makes the signed shift change below \(.00003/j\). The rate and state allowances are \(.0003/j\) and \(.0002/j\). The mixed derivative bound \(2.4(4.9)4+1.13(4.9\cdot12.8+8)<128\) gives the joint Lipschitz estimate \(4\cdot27+2\cdot128<400\). The framed perturbation is bounded by \(400\cdot3\cdot .0003/j\) on the current side, plus \(45\cdot12\cdot .00003/j\) on the delayed side. Including \(.01/j\) on both sides for the errors gives the quotient in line 18. It is at most \(1+8/j\) since \(6.235+.925+7.4/j<8\).

For this run \(p=99\), \(K=24\), \(W_j\) is proportional to \(j^{-99}\), and
\[
 W_{2450}=10^9\cdot2450\,(5.1^2/2450)^{100}<9.697\cdot10^{-186}.
\]
This directly checks the stronger bound printed in the manuscript, beyond the looser guard at line 150. The reembedding factor is \((1+1/j)^{24}\). The quotient after transfer is at most \((1+8/j)/(1+50/j)\le1-40/j\) for \(j\ge1000\). The preconditioned residual consumes \(.0006 W_j/j\), and \(10^6 j W_j\) decreases from less than \(10^{-175}\). This leaves the required slack for the nonlinear term and contraction. The telescoping estimate is \(2W_m(m/j)^{32}=O_j(m^{-67})\). It proves uniqueness inside the balls.

**Onset114, lines 31–50.** For the additional physical identification, the fixed-degree chart is analytic near zero mesh, and the simple roots diagonalize the linear backward solve with signs as in [InfinityCheck114](InfinityCheck114.md), Parts 3–5. At \(s=0\) the slow gain is \(e^{h/2}\). Subtract the values at \(s=0\) and \(h=0\) to obtain the mixed \(O(|h||s|)\) remainder. The critical first row gives the quadratic coefficient below 5. This uses only a fixed degree 199, with free error \(O(|s|^{200})\).

For the positive mesh, at \(u=1/T_j\) the time expression is \(x-\sigma\log\phi_j<x\) on the large tail. Thus \(s_j^2\le T_j\). The ratio of successive real allowances is \(e^{-h}(1+T_j\phi(1))^{-99}\). Its product with \(1+.6h+6T_j\) is \(1-.4h-93T_j+O((h+T_j)^2)\), leaving room for a loss of \(.2h+40T_j\). Also \(T_j^{100}/(d_j\phi_j^{-99})=d_j^{98}T_j\le T_j\), so one can choose the tube constant before fixing the entrance site. For fixed \(h>0\), substitution of \(u=e^{hx}U\) gives \(U\to h^{-1-h\sigma}\) and the linear gauge agrees with the selected germ. The resulting difference \(O_h(e^{-hj})\) goes to zero after propagation by at most \(e^{.7h}\) per step sufficiently far out.

On the common complex disk of two cutoffs \(m,2m\) the discrepancy is \(O_J(m^{-91})\), since \(p-8=91\). Cauchy costs \(m^i\) for fixed degree \(i\), and \(i\le25\). Use the largest dyadic cutoff \(M\le c/(2\epsilon)\) for the positive ray. The summed Taylor remainders through degree 24 are \(O_J(\epsilon^{25})\), and the omitted tails and the real comparison cost \(O_J(\epsilon^{91})\). The coefficient identification uses uniform convergence on smaller position disks and uniqueness of each finite triangular solve, starting with the same terminal polynomial. This avoids attempting to put an \(O(j^{-75})\) bound into the degree-199 tube. Constants in this identification do not enter the finite error budget.

## 3. Signed finite propagation and the fold

**Onset114, lines 63–66 and prefix114, lines 113–129, 143–185.** The seed allowance \(10W_N+10^{-200}+10^6d^2\) covers the two frames of norm below 3, Newton residual, measured midpoint losses \(<10^{-205}\), and variation of the terminal polynomial on the position disk of radius \(d\). Cauchy on the radius \(1/4\) disk at the shifted input suffices. No derivative of the infinite-tail bound is required. Here \(d=0\) or \(10^{-102}\).

Let \(C\) denote the current block and \(D\) the delayed block before attaching the signs. Write \(w=1+A,\ p=\chi-T,\ g=e^{\alpha T}\cosh(\alpha w),\ b_*=e^{\alpha T}\sinh(\alpha w)/w\). At equilibrium the two second components before their relative factor have ratio \((1-\chi)^2/(1+\chi)^2=e^{-4\alpha}\). The common division by \(\alpha^2\) is dropped on both sides of the finite equations. Set \(J=g+(p\pm2)b_*\). Direct differentiation gives
\[
 J_w=\alpha wb_*+(p\pm2)(\alpha g-b_*)/w,\qquad J_T=\alpha J-b_*.
\]
The first rows of \(C',D'\) are \((2+\chi-T,-w),(2-\chi+T,w)\). Since the first residual is \(g_{\rm curr}+G\) and the second is \(f_{\rm curr}-F\), the diagonal sign matrix is \(\operatorname{diag}(-1,1)\) in
\[
 U_i=P_f^{-1}C'^{-1}\operatorname{diag}(-1,1)D'P_f .
\]
It is the same for the slope. The center and slope checks are on the original equations and the recentered uncertainty. Fast Newton termination is unnecessary for validity.

In the notation of [FiniteCheck114](FiniteCheck114.md) substitute \(a=10^{-199}\), \(u=v+d\), \(E=a+10^{19}u^2\). The new test \(2E\le u\) makes \(2d+3000v+6E\le4000u\) valid also when the additive floor matters. For fixed incoming remainder solve \(e_i=U_ie_{i+1}+\eta\) on \(\|\eta\|\le2E\). On the resulting state disk each row has summed Hessian below \(10^4\), using the integral for the divided sinh. Both nonlinear terms after preconditioning cost together at most \(3000\cdot2\cdot10^4(4000u)^2=9.6\cdot10^{14}u^2\). Residual and slope recentering cost at most \(3000\cdot10^{-205}+3\cdot10^{-205}d\). The gain in \(\eta\) is at most \(3000\cdot10^4\cdot3\cdot4000u<1/2\), since the one-step guards give \(u\le2\cdot10^{-30}\). With the available derivative bounds the determinant perturbation is \(<10^{-15}\). The negative determinant and center bounds persist inside the regular interval. The convexity margin in [InspectHorn110](InspectHorn110.md) is \(6-(16+4\cdot.62).958/3>.098\), selecting the real solution. Complex continuation uses local uniqueness.

At odd \(i\), the stored inputs are the radius at \(i+1\), the error budget \(E_i\) and \(U_i\). At the next even index the substituted formula has radius
\[
 \|U_{i-1}U_i\|v_{i+1}+2\|U_{i-1}\|E_i+2E_{i-1}.
\]
The latter budget uses the already established odd radius. The one-step and paired formulas are each upper enclosures, so either outcome of the minimum is valid even if two interval bounds overlap. The last unpaired step is site 1.

**Lines 130–137, 186–201.** At the stationary site set \(v=2+\chi-T,\ w=(2+\chi-G)/v\), and write \(f=J-F\) using the minus sign. With \(H=\alpha g-b_*, Z=p^2+w^2-4\) one obtains
\[
 D_0=v f_T|_w+w f_w=2pH+\alpha b_*Z,\qquad
 (D_0)_w=2p(\alpha^2wb_*-H/w)+\alpha(HZ/w+2wb_*),
\]
\[
 (D_0)_T|_G=-2H+2p\alpha H+\alpha^2 b_* Z-2p\alpha b_*+(D_0)_w w/v .
\]
The last term is essential. Along the same elimination \(f_T|_G=D_0/v\), \(w_G=-1/v\). Thus the tested matrix really is the derivative of the model with affine delayed input. In particular the position column is \((-f_w G_y/v-F_y,-(D_0)_w G_y/v)^t\). The additional transfer tested at line 199 acts on the delayed state before the factor \(P_f\). It includes \(F\) in the first row and both delayed derivatives in forming that row.

Apply the radius \(10^{-7}\) fold estimate of [FiniteCheck114](FiniteCheck114.md). The measured bounds on \(T,v^{-1},w\) keep \(\|w\|<2.2\) and \(\|T\|<1.1\) throughout. On this ball the delayed and current bounds give an absolute residual bound \(10^4\). Cauchy gives \(10^{20}\) for the quadratic remainder factor at displacement at most \(10^{-8}\). For \(d=10^{-102}\), the missing linear and nonlinear contributions to the true model are at most
\[
 Q_d\le 3000\cdot10^{-168}+10^{20}(2d+3\cdot10^{-168})^2<4\cdot10^{-165}.
\]
The affine residual is \(R_0+M\delta\). On the half ball the correction map has gain at most \(20Q_d/d<8\cdot10^{-62}\) and image norm \(<10(10^{-104}+Q_d)<1.1\cdot10^{-103}\). The strict critical collar tests identify this solution. The difference between the true shift and \(-M^{-1}R_0\) costs at most \(10Q_d\).

**Lines 202–211 and Onset114, lines 74–79.** The gauge multiplies the position by \(-h/2\). Consequently the first component of \((h/\epsilon)M^{-1}R_0/2\) is **added**. The remaining stripped error costs at most \(.5005\cdot4\cdot10^{-164}<3\cdot10^{-164}\). The coefficient index is \(n-1\), hence the worst allowance is \(3\cdot10^{-164}2^{576}<7.420\cdot10^9\). Reading the rounded enclosures in [prefix114.log](../computations/prefix114.log) with their printed radii gives the stated open bounds for \(B_{16}\) and \(B_{25}\). The sign checks give the opposite phase for every \(3\le n\le25\). The lower bound 26 follows directly. The upper bound and existence of a neighboring pair with nonnegative product additionally invoke the previous eventual-phase theorem, under its hypotheses. Otherwise strict alternation would preserve the wrong phase indefinitely.

## 4. Branch, precision and Fourier checks for the slope

These checks use the sensitivity and moving-end estimates of [Slope114](Slope114.md), Parts 2–3, as separate inputs. The first two coefficients are ordinary, unscaled coefficients here. They are weighted only in the error analysis.

**slope114, lines 9–31.** For \(u=u_0+\epsilon u_1\), \(h=\epsilon\bmod\epsilon^2\), the two time coefficients are
\[
 u_0-\sigma_0\log u_0,\qquad
 (1-\sigma_0/u_0)u_1-u_0^2/2+\sigma_0u_0-\sigma_1\log u_0.
\]
In particular one must expand the logarithm before removing the factor \(h\). The Horner rule of [harmonic114](../computations/harmonic114.py) does so. The critical fixed point \(u=Y+\sigma_0\log u\) maps the closed lower half-plane \(\Im u\le-26\) into itself for the observations at height 39, with contraction \(<2/26\), using \(1.88<\sigma_0<2\). The translated endpoint is still in that domain. All the square roots use the principal branch there. For a residual below \(10^{-168}\), the constant correction is below \(2\cdot10^{-168}\). At either end \(4500<|u_0|<10^4\), since \(|Y|<5100\) there and \(R>5100+2(\log R+\pi)+1\) for \(R\ge10^4\). With \(|u_1|<10^9\), \(|\sigma_1|<2\), the derivative of the linear expression in \(u_0\) on this tiny correction disk is bounded by \(2\cdot10^9/4499^2+10001+2+2/4499<11000\). Solving the linear equation therefore costs less than \(5\cdot10^{-164}\) in the first coefficient. Both corrections fit comfortably inside the \(10^{-145}\) rectangular bumps. The critical branch test allows an independent residual \(10^{-64}\), which costs \(<10^{-62}\) after the square root and degree-60 chart evaluation.

**Lines 32–72.** The six origins are enclosed rationals \(j/3-39i\). The signs alternate at every site. For negative indices the Python power of \(-1\) returns an exactly representable \(+1\) or \(-1\). The endpoints both take the positive sign. The right initial chart is compared with its recentered proposal in both coefficients. The loop visits \(4999,4998,\ldots,-5000\), exactly 10,000 equations per observation. The width and center residuals are checked after recentering. The order-zero distance to the signed critical chart and the linear coefficient test hold at every site. The order-zero state lies in the injective ball about the critical chart. In particular \(|u|^{-1/2}\le1/\sqrt{26}<.2\), where the normalized current inverse is bounded by \(3\cdot2.5\). A change on the radius \(10^{-12}\) ball gives preconditioned derivative variation at most \(7.5\cdot10^{-6}\). Identifying the constant solution with the **forced** orbit uses the measured residuals as forcing, starting with the delayed-block change from the seed. Invertibility then identifies the linear solution. The projected displacement is a proposal obtained by inversion in the second component. The separate joint endpoint test at lines 69–70 bounds both components at this proposed time. The extraction does not require an exact zero of the fast coordinate.

For \(r_j=\max(26,|Y+j|/2)<2600\), the normalized second row costs a factor below 2. A common upper estimate for the weighted forcing from the initial rounding and all intermediate equations is
\[
 2(10000+100)\,2600^{3/2}\,(1+\eta_{5000})10^{-131}<2.679\cdot10^{-122}.
\]
The factor \(1+\eta_{5000}\) converts the tested maximum of the two coefficient sizes to their weighted sum. Including the output discrepancy costs at most
\[
 10^{12}(2.679\cdot10^{-122})+
 10^6\,2600^{3/2}(1+\eta_{5000})10^{-128}<10^{-108}.
\]
Removing the weight and applying the Fourier amplification then costs at most \(10^{-108}10^{27}5000^4 e^{39\pi}<1.016\cdot10^{-13}\).

**Lines 73–107.** The absolute spatial norm at .23 is tested separately for the two mesh coefficients. The first projection multiplies by \(e^{i\pi j/3}e^{39\pi}/6\), so the frequencies remaining are \(1+6l\) in the convention \(e^{-i\pi kY}\). The two geometric sums from heights 27 and 60 give
\[
 10^{42}e^{39\pi}
 \left(\frac{e^{-84\pi}}{1-e^{-72\pi}}+
       \frac{e^{-105\pi}}{1-e^{-126\pi}}\right)<4.01\cdot10^{-20}.
\]
The \(10^{-11}\) component allowance covers these errors and the separate dyadic truncation estimate. The time proposal used by prefix113 is also the trial time of prefix114 through degree one. The above position displacement bound gives error \(<1.1\cdot10^{-103}/r<2\cdot10^{-96}\) for either of its first two unscaled coefficients, in addition to literal interval arithmetic. One need not infer a time error from the shortened printed decimal enclosures for \(B_1,B_2\).

Finally \(1/h-1/\epsilon=-1/2-\epsilon/12+O(\epsilon^2)\), giving the negative sign in the auxiliary series on line 99. The conjugate series on the left multiplies **both** the stationary exponential and the mean correction. The real time jet uses the same rectangular inflation, which is harmless. The tested slope interval implies \(2\pi^2(29.24)/232>2.4878\), the smaller relative lower bound of the two orders. This compares two asymptotic terms only.
