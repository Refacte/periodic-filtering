# Fold review and a mixed-radius projection

Line counts include blank lines in [Far119](../paper/Far119.tex), [Rebase119](Rebase119.md), [larger119](../computations/larger119.py) and [FiniteReview119](FiniteReview119.md). The old proofs survive on their stated analytic and physical hypotheses. Sections 5–7 below give stronger bounds. The [row replay](../computations/foldrow120.py) adds two checks to an unchanged site calculation. The [scalar checks](../computations/foldcheck120.py) cover the additional inequalities.

## 1. Theorem 181

**Far119 lines 132–142, Rebase119 part 1.** The old tube refers to exact mesh jets through degree 229 at every spatial degree through 641. The estimate is uniform as a function of a position of norm at most three. Changing the position norm from \(r=2^{-12}\) to \(R=2r\) restricts the allowed positions. Changing the output norm instead costs \(2^{229}\) for a generic vector. The frame is removed at the lower norm, so it costs three, and the factor \(2^{229}\) applies to the discrepancy only. At \(J=2450\) this argument would fail with the discrepancy already measured against degree 269. The \(10/j\) drift of Section 593 is relative to the original radius \(W_j\). After shrinking the tube by 1000 it leaves \(.01 W_j/j\), enough for \(.0006 W_j/j\). Even the factor \(10^{-4}\) of Section 604 works.

**Lines 143–150, larger119 lines 19–65.** At \(R\) the bound on \(J\|h\|\) doubles. The exponential time coordinate gives \(\|hv\|/2<.612\) on the stated relative ball. The majorants for logarithm and reciprocal must be applied separately to the exponential and sinh quotient. This yields invariance, the .029 bound for \(s\) and the .002 gain. Radius conversion in the script uses \(2^{18k}\) on trial states and \(2^{16k}\) on cached chart and parameter data. The trial centers are dyadic midpoints. The coefficient inputs in the latter cache retain their enclosures. Thus the very large rescaling acts before any claim of accuracy of a proposed solution. Hash guards bind the trial, serialized chart and decompressed trajectory.

The time residual is checked in its original equation. In the numerator logarithm one can pad \(u\) and \(h/\epsilon\) after slot 229, since both are multiplied together with an extra factor \(\epsilon\). Dropping the identically zero constant of the logarithm leaves all 230 slots. A numerical test of overlap with zero alone would be inadequate for the division. In the second logarithm the positive constant and the nilpotent part determine the jet unambiguously even if the norm of \(\widehat u-J\) exceeds \(J\). The residual and the log bound show that the associated \(v\) belongs to the .02 ball, identifying the center at the shifted input. For the inverse in the slope formula, the explicit .001 guard is on the retained parameter. The exact inverse costs less than .001001 by Neumann, also following directly from \(\|s\|<.029\) and \(\|\sigma\|<2\). In fact \(.029^2/(1-2(.029)^2)<.001\) proves the same .001 for the true inverse. Cauchy on the half-unit position circle gives the .058 derivative of \(s\). The retained polynomial on .034 bounds its derivative on .029 by 200, so the allowance 500 is sufficient.

**Lines 151–168, larger119 lines 66–115.** The constant finite frame is common to the two calculations. Matrix and vector maxima use upper endpoints in prefix114.py. The finite derivative has signs \(\operatorname{diag}(-1,1)\) on the delayed Jacobian. A block accumulates a signed product on the left and a scalar forcing gain initialized at zero. For each partial block the new bounds are \(pP\) and \(c+pC\), where \(P,C\) are the accumulated suffix bounds, \(p\) is the block product norm and \(c\) the block forcing gain. The maximum is tested before reset and includes the short last block. The value about 269657.1 is an iterated **upper estimate**. Its failure to fit 250000 does not prove that the exact operator norm exceeds 250000. The bound 270000 passes. The small \(b_1\) is checked independently by signed propagation. It does not follow from the maximum gain budget.

For the regular equations \(w=1+A,\ \|w\|<2.1,\ \|T\|<1.1\). The \(\chi=\tanh\alpha\) argument changes when the complex rate varies. The .00162 total increment gives an exponential change below .023 and a geometric inverse bound for \(1+e^{2\alpha}\), with \(\|\chi\|<.8\). The larger rate floor covers the omitted slots in both the preconditioned residual and the two state derivatives. For the fold the smaller auxiliary rate disk in Part 3 of FiniteReview119 remains valid. The interval tests of the determinant at scalar centers, width signs, inverse widths and fold inverse do not require any ordering of complex series.

**Lines 169–177 and larger119 lines 116–144.** The old small displacement radius alone would not identify the larger solution. Both solutions restrict to the old norm with the larger uniqueness balls, since all trial midpoints agree under power-of-two rescaling. Two approximate large time centers can be compared via their positions shifted by the original residuals, within \(4\cdot10^{-80}\) of each other. Their affine contributions differ by less than \(10^{-75}\) by the half-unit Cauchy estimates, including slopes times the displacement. After multiplying by 270000 this is below \(10^{-69}\), inside the slack of the common state ball. Equivalently one can identify the scalar solution first, then use the invertible constant Jacobian to identify each higher slot. The row starts with the negative first row of \(h_e I_0 H/2\), multiplies each forcing before advancing to the next row, and includes the terminal exactly once. Forward and transposed evaluations have common derivative data. Containment of zero in their difference is a consistency check. The identity itself is Theorems 171 and 172. In the final signed physical multiplier the denominator is \((j-1)!\) at \(j=228,229\), not \(j!\).

## 2. Theorem 182

**Far119 lines 181–197 and FiniteReview119 part 6.** The argument is back at \(r\). The smaller terminal discrepancy is computed in physical components, then multiplied by the constant inverse frame. This gives \(6.6\cdot10^{-61}\) before adding the forcing. Adding \(10^{-59}\) still fits \(1.07\cdot10^{-59}\). With \(d=V=6\cdot10^{-52}\), the state gain and half-ball fold gain are below \(2\cdot10^{-34}\) and .57 respectively. The state and eliminated fold residuals are preconditioned by invertible operators. Differentiating the translated state iteration at its fixed point gives the original state derivative up to such an operator. The solved fold derivative is the Schur complement. The Neumann criterion applies to both, and hence to the entire Jacobian. This is stronger than invertibility of a frozen affine surrogate.

Every finite implicit equation has jet-linear derivative and invertible frozen scalar diagonal. Its differentiated solution therefore has jet-linear derivatives in each input slot, by induction using the chain rule and the inverse. Local uniform convergence for the selected orbit gives convergence of those derivatives on smaller balls by the complex Cauchy formula. Consequently this remains a Taylor substitution, which arbitrary holomorphic maps of a jet vector need not be.

**Lines 198–202.** The term subtracted before differentiating is the terminal error at the *trial* position. The maximum variation on the full displacement ball is bounded by \(2(6.58\cdot10^{-61})d+10^{-77}d+15d^2<10^{-101}\). The quadratic allowance comes from the mixed Cauchy estimate 27 on the two independent circles of radius \(1/3\). The projected bound is uniformly strictly smaller than \(10^{-80}\) by the explicit scalar margins. Cauchy on complex lines with radius tending to \(10^{-59}\) gives the stated strict operator bound. The second derivative on two copies of a high input vanishes because the corresponding mesh ideal squares to zero. Integration is first justified in the open ball and then extended by uniform continuity to its boundary. This makes the degree-115 threshold sharp for that algebraic argument alone.

## 3. Theorem 183

**Far119 lines 206–232 and FiniteReview119 part 7.** Testing the differential comparison on constant sign vectors controls a single coefficient row sum. This does not bound the sum of the errors of the coefficient rows by the same number. The proof uses the constant-row interval and subtracts its lower bound from the full computed row budget before charging the first-slot error. The \(12(h+k)\) factor includes both frame changes. The high forcing has norm at most \(8.2\cdot10^{-60}\) and its norm at the smaller original radius only decreases. The true moving discrepancy is bounded by \(8.75\cdot10^{-61}\) using the direct check in orbitcheck119.py. Rounding the intermediate physical discrepancy to \(2.19\cdot10^{-61}\) and multiplying by four would give \(8.76\cdot10^{-61}\), which also suffices for the combined budget.

All differences of the solved tuple start in degree 228 by jet linearity. The second output has the negative orientation. Choosing the first input and then the second gives independent centered half-widths after paying the cross term \(|b|h\) in the second coordinate, and the true output bounds of Theorem 181 allow recentering at zero. All quantifiers concern the comparison class omitting the equations beyond \(J\). The negative and positive examples do not violate a sign statement restricted to the selected infinite orbit.

## 4. Theorem 184 and its physical application

**Far119 lines 237–256, Cubic119.lean.** The iteration preserves \(F_1\). Telescoping in each argument puts the two bilinear increments in \(F_{i+1}\) and all three trilinear increments in \(F_{i+2}\) for a difference in \(F_i\). Since \(F_4=0\), three applications give a constant on \(F_1\). The cubic summand of the second iterate has no effect in the third, and the two ordered bilinear cross terms are both required. A nonsymmetric example is the positive ideal in the free associative algebra on two letters modulo words of length four, with \(B(x,y)=x\varphi(y)\) where \(\varphi\) switches letters and \(C=0\). Taking \(a=X\), one gets \(b=XY\), \(B(a,b)=XYX\) and \(B(b,a)=XYY\). Replacing their sum by twice either term fails.

For the application, reduction of the exact derivative and its inverse modulo \(\epsilon\) gives inverse constant matrices. Replacing inputs by their true degree-62 truncations preserves those constants. A matrix with invertible constant part over the truncated ring has an inverse by the finite geometric series. No equality to a decimal proposal is used, and no convergence of the infinite position series follows. The precise remaining numerical issue is the enclosure of these lower coefficients.


## 5. A posteriori gains at three radii

**Claim.** With the hypotheses of Theorem 181,
\[
 \|Y-y\|_R<2.4\cdot10^{-43},\qquad
 |S_{225}|<2\cdot10^{534},\qquad |S_{226}|<4\cdot10^{536}.
\]
The last two estimates use all three radii \(r=2^{-12}\), \(R=2r\) and \(2R\). Work in the algebra of jets modulo \(\epsilon^{230}\). The main solve remains at \(R\), and all the constants below refer to its actual solution. The outer norm is used only for one projected term.

**A sharper spatial argument.** Let \(E(z)=(e^z-1)/z\). By the analytic kernel proof in Theorem 188, the sum of absolute coefficients of \(E(z)^{-1/2}\) at \(0\le z<2\pi\) is exactly
\[
 2-C+u/C,\qquad u=z/4,\qquad C=\sqrt{u\cot u}.
\]
Indeed on replacing the variable by \(iz\) the positive-degree even terms are all negative and the imaginary terms all have negative imaginary part. The constant is one. This also gives an upper bound for the norm at a jet argument of norm at most \(z\).

Use the exponential time equation of Section 592 in the .01 relative ball \(\|v-j\|\le .01j\). At the two pairs of site and radius
\[
 (j,a)=(j,rJ/j)\ (j\ge J),\qquad (j,a)=(J,2R),
\]
take the respective upper bounds \(z=1.01Jr/(1-r)\) and \(1.01J(2R)/(1-2R)\) for \(\|hv\|\). Both have \(t=z/2<1.21\). The same exponential and sinh quotient factorization gives
\[
 3+2\{\log j-\log(.99)+t-\log(2-\sinh(t)/t)\}<.01j .
\]
This follows at the left endpoint and by decrease after division by \(j\). The exact \(\sigma\) costs less than two by the .01 estimate. The spatial norm is bounded by \((2-C+u/C)/\sqrt{.99j}\), hence
\[
 \|s_j\|_{rJ/j}<1.162/\sqrt j,\qquad
 \|s_J\|_{2R}<1.72/\sqrt J<.035 .
\]
Both map derivatives in \(v\) cost below .003 since they are \(\sigma/u_{\rm time}\), where \(u_{\rm time}=vE(hv)\). The first bound applies on the entire original position ball. For the second one we use only the trial \(y\), of norm less than two also at \(2R\) by the new replay. The time jets agree on restriction by uniqueness of the constant and the triangular equations. There is no claim that the true position has small norm at \(2R\).

**Reducing the infinite contribution.** Keep the old charts, transport, position and moving frames of Theorem 170. Enlarge the independent spatial residual disk from .038 to \(b=.03995\). In the shift equation on this disk take \(\|w-1\|\le.002\). Writing
\[
 D_*=(1-2\log(.998))/(1-2r/(1-r)),
\]
the map has displacement bounded by
\((b^2+r/(1-r))D_* \exp(rD_* /(1-r))<.002\) and derivative below .004. Thus the delayed spatial argument costs at most \(b/\sqrt{.998}<.040\). Each chart field costs below \(.207/(1-r/.007)<.22\) by Theorem 169. The two normalized residual components cost below 100 by the same formulas as Orbit118, Part 2. Explicitly, the first component costs at most \(2(2.8+1.22)(.22)\). For the second use \(\|g\|,\|b_*\|<5\) from \(e^{1.44}<5\) and the integral formula. Its bound is \(1.03(1.06)^2\,5(1+3.02)<100\).

Vanishing through spatial degree 641 and geometric summation, with \(1/(1-1.162/(b\sqrt J))<3\), therefore bound the residual times the inverse current block by
\[
 600 \left(\frac{1.162}{b\sqrt j}\right)^{642}.
\]
The old tube already bounds the solution and its segments to the exact \(F_{641}\) chart. The inverse and delayed transfer estimates on these segments are unchanged. Put
\[
 \widetilde W_j=20j\left(\frac{1.162}{b\sqrt j}\right)^{642}.
\]
Bernoulli's inequality gives
\[
 (1+33/j)(1+1/j)^{229}\widetilde W_{j+1}
 \le(1-50/j)\widetilde W_j,
\]
since \(91-50-33>91\cdot50/J\). The spare debit \(50\widetilde W_j/j\) covers the residual. Apply the positive-part argument of Section 604 to the difference from \(\widetilde W_j\). The remote error vanishes after transport since \(320>262\). This bounds the *same* selected solution by \(\widetilde W_j\) in the moving frame. Convert to physical components at \(r\), then to \(R\), at cost
\[
 3\cdot2^{229}\widetilde W_J<7.41\cdot10^{-75}.
\]

## 6. Smaller displacements at the existing solution

In the notation of Section 597 at radius \(R\), the bound on \(\|h_e\delta/2-D_*\|_R\) is \(1.15\cdot10^{-43}\) by Section 608. The signed affine correction \(D_*\) itself costs below \(3\cdot10^{-80}\) by the site replay. Since \(h_e\) has constant one and absolute norm below 1.001, \(\|h_e^{-1}\|_R<1/.999\). This proves the position assertion. Write \(d_y=2.4\cdot10^{-43}\) and retain \(d=3.21\cdot10^{-41}\) for the two fold variables. The signed intercept verification in [the replay](../computations/foldrow120.log) yields \(\max_i\|b_i\|_R<3.4\cdot10^{-48}\). The state ball already proved in Section 608 now gives
\[
 \max_i\|e_i\|_R
 \le \max_i\|b_i\|_R+.09 d_y+4\cdot10^{-43}<V,\qquad V=4.25\cdot10^{-43}.
\]
This estimate at the actual solution does not require a new contraction on the smaller ball.

For the rate, the .05 bound in [gauge117](../computations/gauge117.log) gives omitted tail at most \(2(R/.05)^{63}/(1-R/.05)<10^{-125}\). Cauchy on the existing rate disks charges less than \(10^{-110}\) in each of the regular and fold remainders, including both preconditioned blocks in the former. For a regular second component with the rate held at the retained polynomial the Hessian sum is bounded by \(4e^{3.2}\cdot8<800\). Each derivative through order two of \(g,b_*\) has norm at most \(e^{3.2}\) by their exponential integral formulas with \(\|\alpha\|<1\), \(\|w\|+\|T\|<3.2\). For the multiplier of \(b_*\) allow \(3.9\) and two first derivatives of magnitude one. The first components are quadratic and cheaper. The Taylor factor \(1/2\) cancels the two blocks. After preconditioning take
\[
 A=3\cdot10^7 V^2+10^{-110},
\]
since \(3000\cdot800\cdot9<3\cdot10^7\).

At the fold use a .01 complex line disk only for varying the physical state and center, with the rate held fixed. The change of \(G=(2-\chi)A_{\rm state}+(1+A_{\rm state})T_{\rm state}\) is below .06. The denominator \(2+\chi-T\) changes by at most .01 and initially has inverse norm below one. The width moves by at most \((.06+2.1\cdot.01)/.99<.09\). Thus the bounds \(\|w\|<2.2,\ \|T\|<1.1\) from the fold estimate still apply, and both residuals cost below \(10^4\). Cauchy's quadratic tail bound now gives
\[
 A_0=2\cdot10^8(3V+d)^2+10^{-110}.
\]
This larger line disk does not change the separate \(10^{-7}\) rate disk.

## 7. Projecting only the trial spatial omission at twice the radius

Write \(H(w)=(F_{641}-F_{269})(s_J(w))\), in physical components using exact chart coefficients. In \(R\) subtract \(H(y)\) from the omitted spatial terms at the true position. On the position circle of radius \(10^{-5}\) about \(y\), the argument costs below .02661 by the time derivative bound .058 of Section 607. Thus \(\|H\|\) costs below \(3.58\cdot10^{-49}\) there. Cauchy charges
\[
 \|H(Y)-H(y)\|_R\le 3.58\cdot10^{-49}d_y/(10^{-5}-d_y)<10^{-86}.
\]
For the mesh omissions in degrees through 269 use the other bound \(B_{641}(.009,.036)<.191\), giving \(.191(R/.009)^{63}/(1-R/.009)<10^{-80}\) at the true argument. The time and slope errors of Section 607 and the sharper tube above now give the terminal error *apart from* \(P^{-1}H(y)\) in the constant finite frame at \(R\) bounded by
\[
 E_{\rm loc}=3(7.41\cdot10^{-75}+10^{-80}+10^{-76}+5d_y^2+10^{-86})<2.26\cdot10^{-74}.
\]

For the remaining term reweight only the computed terminal row and trial spatial omission, after solving the finite equations. The additional row check multiplies slot \(k\) by \(2^k\) in the same transposed polynomial and gives \(\|R_J\|_{2R}<153000\). This bound needs no state contraction at that radius. At the trial argument \(\|s_J(y)\|_{2R}<.035\), so the sum over spatial powers starting at 270 is bounded by Theorem 169 at .040. Write \(\xi=\epsilon/R\). For \(k=228,229\),
\[
 |[\xi^k]R_J P^{-1}H(y)|
 \le 2^{-228}\cdot153000\cdot3
 \frac{.207}{1-2R/.007}\left(\frac{.035}{.040}\right)^{270}
 <6\cdot10^{-80}.
\]
The factor is \(2^{-k}\) because the product is bounded at twice the radius. It cannot be applied to the unknown terminal error in its entirety.

The two stripped coefficient errors now cost at most
\[
 7.7\cdot10^7 A+.501\cdot8 A_0+88000 E_{\rm loc}+6\cdot10^{-80}<2.41\cdot10^{-69}.
\]
Multiply by \(7.2\cdot10^{602}\) and \(1.28\cdot10^{605}\), respectively, and add \(10^{440}+40\) to each bound as in Theorem 181. This proves the two improved estimates. The bounds still span the sign thresholds. No claim of physical onset at 230 follows.
