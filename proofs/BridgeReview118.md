# The physical prefix and the high-order bridge

[Edition 117 statement](Stationary117.tex) · [Detailed proof](Bridge117.md) · [Chain](../computations/chain117.py) · [Additional checks](../computations/bridgeaudit118.py) · [Transcript](../computations/bridgeaudit118.log)

The two conclusions survive this review with their analytic dependencies. The time estimate in Section 584 needs the standing lower restriction on the site, and the short scalar tests omit two small factors. The old standalone trajectory checker also needs the original decimal proposal file bound to its chart. The present package checks that binding. Lines below refer to the unaltered edition 117 files, counting blank lines.

The tests at the end improve the direct bounds to
\[
             |S_{225}|<10^{1317},\qquad |S_{226}|<4\cdot10^{1322}.
\]
These intervals still do not give the signs. The proof reuses the certified finite orbit of Theorem 165. It is independent of a high-degree transposed calculation.

## 1. Time and signed progression

**Stationary117 lines 177–187 and Bridge117 lines 7–15.** Assume \(j\ge J=2450\) throughout. The clause with only \(ja\le .00935,\ a\le a_0=2^{-18}\) cannot hold in general. For \(j=1,y=3\) the constant time equation would read \(u-\sigma_c\log u=4\), impossible within .02 of 1 since \(|\sigma_c|<2\). Every actual range in the table already has \(j\ge J\).

At the prescribed large site the time equation is
\[
 F(u)=\log(1+hu)/h+\sigma\log((1+hu)/u)=j+y.
\]
Use the removable quotient. On the .02 ball relative to \(j\) one has \(|hu|\le x=.0094(1.02)\) and \(|1/u|\le1/(.98j)\). After removing the scalar \(\log j\), the two logarithmic series cost less than .022 and .011. Separating the first nonlinear denominator in the expansion of \(\log(1+hu)/h\) gives \(1.02jx/(2(1-x))\) as claimed. The self-map inequality after division by \(j\) is strongest at \(J\) since \(\log j/j\) decreases. As \(F'(u)=(1-\sigma/u)/(1+hu)\), the contraction gain is at most
\[
             \frac{x+2/(.98J)}{1-x}<.012 .
\]
The .98 in the denominator is missing from the shorter numerical guard in bounds117 line 17. The corrected check passes. These series converge also in the finite jet algebra. The large branch has \(s_j=(-1)^j u_j^{-1/2}\) and \(|s_j|\le1.02/\sqrt j\).

**Bridge117 lines 19–35.** Low mesh slots of the degree-139 chart are a restriction of the 269 computation. For degrees above 62 multiply the individual majorants of Theorem 164 by \(\sum_{k\ge63}(a/\delta)^k\) and the largest spatial ratio to the power 139, using at least one for that ratio. At smaller \(a\) the whole nonconstant estimate scales by \(a/r\) or better. For the far chart only, degrees 140 and above are charged separately at \(1.1/\sqrt j\). Estimates for both the old and the enlarged radii appear below.

Set \(w=u_{j+1}/u_j\). Subtracting the two time equations and keeping the local logarithms gives
\[
 \log \frac{1+hu_j w}{1+hu_j}
   = h(1+\sigma\log w)/(1+h\sigma).
\]
This implies the stated update and \(X_h=-s_j w^{-1/2}\). The branch is determined by the constant term near one and invertibility of the time derivative. The two adjacent jets agree even when their norm radii differ. Reembedding delayed errors then costs at most \((1+1/j)^K\). At spatial radius .20 the ratio stays in the .1 ball. At .009 (or .013 in the enlarged calculation) the .001 ball suffices. The shifted radii fit .23 and the respective small chart radius. On these disks the exponential integral for the width quotient is regular and gives the block bound \(10^5\) with ample margin. The exact chart equation cancels through \(l\), so the geometric Cauchy tail costs at most \(2\cdot10^5 b_j\). This step uses the exact pole removal and triangular identity of Section 420. Overlap with zero in ball arithmetic alone could never justify the cancellation.

**Bridge117 lines 37–42.** At the actual \(s_j\), on \(|w-1|\le1.06/j\), bound the update factor \(D\operatorname{exprel}(hD)\) by 1.002 and its \(w\) derivative by 2.01 using \(D'e^{hD}\). Multiplication by \((1.02^2+.0094)/j\) proves invariance and the gain \(2.12/j\). At a common \(w,s\) compare first with \(1+\sigma\log w\), then with \(1+\sigma_c\log w\). The denominator and exponential changes together cost at most \(4|h|\) by the geometric series bound \(2|h|/(1-2|h|)\) and \(|\operatorname{exprel}(z)-1|\le |z|e^{|z|}/2\). The coefficient multiplying \(j^{-2}\) in the difference is bounded by
\[
 4(1.02)^2(1.06)\frac{J}{J-1.06}\frac1{1-2.12/J}<4.6 .
\]
The factor \(J/(J-1.06)\) is absent from bounds117 line 25. The new scalar check includes it. Multiplying \(1.03a+4.6/j^2\) by \(.53/\sqrt j\) yields the claimed shift difference.

## 2. Infinite-end identification

**Stationary117 lines 189–209 and Bridge117 lines 46–63.** The inverse bound less than three concerns the normalized **framed** current block. For the critical polynomial use the absolute coefficient estimates at .27, which apply to a jet input. The critical derivative costs at most \(.6/.27\) since \(i(|s|/.27)^{i-1}\le1\). For the state deviation use
\[
 .021a+(.6/.27)(.012a+.000021/j)+10^{-12}/j+10^{-51}/j
        <.05a+.00005/j.
\]
The \(10^{-51}/j\) term covers the enlarged far tail below. The constant chart from spatial degree 61 on costs at most \((1.1/(.23\sqrt j))^{61}\) through the available low degrees. On the interpolating segments both state components stay below .1. In the normalized blocks, state partials of the two hyperbolic functions through order two cost at most 4 by the integral formula. The pure second and mixed rate-state partial bounds follow from \(1.13(5.9)4<27\) and \(2.4(4.9)4+1.13(4.9\cdot12.8+8)<128\). The four state terms and two rate terms thus give 108 and 256. Multiplying by three and adding the delayed frame cost \(45\cdot12|X_h-X_0|\) and \(.01/j\) yields \(\Delta\). The critical estimates in [Infinity100](Infinity100.md) use coefficient sums and exact vanishing of the first-row linear term. Perturb the framed inverse by a Neumann series, which gives the fraction in Section 584 and the two scalar majorants checked in [Bridge117.lean](../lean/Bridge117.lean).

For clarity, the tube argument can use a frozen inverse at the polynomial center. On a framed radius \(W_j\) (or \(H_j\) below), the transported delayed radius after reembedding is no larger than the current radius. The state perturbation is at most three times this radius per block. The two nonlinear remainders after preconditioning cost at most \(10^6\) times its square, with gain at most \(10^6\) times the radius in the current variable. These follow directly from the preceding second partial bounds. The radii times \(j\) are below \(10^{-70}\), so the strict linear slack dominates the nonlinear terms. This gives existence, uniqueness and holomorphic dependence on each ball. Perturbing the linearized blocks throughout that ball still leaves the stated derivative bounds because the reserve \(.01/j\) covers the changes.

Writing \(p=(l-1)/2\), one has \(W_j\) proportional to \(j^{-p}\). The reembedding and the derivative consume at most
\[
 (1+54/j)(1+1/j)^{K-p}\le(1+54/j)/(1+72/j)\le1-10/j .
\]
The force consumes only \(.0006W_j/j\). Transport of the discrepancy between any admissible seeds at \(m\) to a fixed earlier site \(j\) costs at most \(2W_m(m/j)^{K+54}\), which tends to zero. There is no division by a shrinking margin in this limit.

The orbit selected by the tubes must be identified separately. In [InfinityCheck114](InfinityCheck114.md), lines 91–148, use the actual finite analytic spatial chart before reducing mesh order. At the real tail, \(d_j=e^{-h(j+y)}\), \(\phi_j=(1-d_j)/h\), \(T_j=d_j/\phi_j\). The free defect is \(O(T_j^{p+1})\), hence absorbed by \(D d_j\phi_j^{-p}T_j\) with large \(D\). The real radius ratio times the derivative has first-order terms \(-.4h+(6-p)T_j\). For the printed \(40T_j\) reserve one needs \(p>46\), stronger than the positivity of \(p-6\) alone. Both \(p=134,320\) suffice. At fixed \(h>0\) the matching linear normalization gives an \(O_h(e^{-hj})\) discrepancy from the true germ at large \(j\). The eventual derivative bound \(e^{.7h}\) forces equality in the limit. In the complex dyadic estimate the derivative costs \(1+8/j\) after taking a sufficiently late fixed joining site and small disk constant. A dyadic difference costs \(O(m^{-p+8})\) on \(|\epsilon|\le c/(2m)\). Cauchy through the remainder after order \(K\) needs \(K+1<p-8\), which holds here. The finite polynomial cutoffs have the same jets in both constructions by the common scalar inverse branch and triangular invertibility. Local uniform convergence in position and Cauchy on smaller position disks allow substitution of position jets. No single fixed analytic disk for the full physical solution in the mesh parameter is used.

## 3. Theorem 165 and the archived verification

**Stationary117 lines 214–229, Bridge117 lines 83–96 and chain117 lines 9–58.** The raw recurrence uses 343 slots and \((269-3)/2=133\) for its last pair index. At most 134 odd divisions leave 209 raw slots. The direct cycle uses \(m=134+62+4=200\), hence 404 slots in the square-root variable. After extracting 201 ordinary entries and stripping at most 134, at least 67 remain. The earlier cycle sign convention converts \(Z=-\epsilon\) by \((-1)^i\) on even slots \(2i\). The spatial substitution has multiplier \(\ell_*^i \binom{-i\beta}{k}(h/\epsilon)^{-k}\) before the common strip at degree \(i+2k\). This follows from the recurrence factor in prefix114 lines 49–60. All divisions by powers of the mesh require the analytic identities cited above. The cache gives orders 0 through 62 at \(2^{-16}\), then the coefficient at \(i\) is multiplied by \(4^{-i}\). The archived chart bound and nonconstant variation were rechecked independently from the parsed decimal balls.

The proposal pass retains only the first 17 position terms. Its output can be arbitrary provided the final verification succeeds on the same proposed position. The exact large root at the perturbed position \(y+\rho\), where \(\rho\) is the directly tested time residual, equals the numerical time center by contraction and the .02 test. The position derivative is \(-s(1+hu)/(2(u-\sigma))\). Cauchy on a position ball of radius \(1/2\) about the proposal bounds the shift of the chart and its slope at this residual. Since \(|\rho|<10^{-301}\) and terminal value and slope midpoint errors are below \(10^{-300}\), they fit the \(10^{-285}\) floor. The infinite-end error costs at most \(9W_J\) after changing frames. This yields the starting radius in Section 585.

**Chain117 lines 59–108.** Use the two residual rows \(C_1+D_1,\ C_2-D_2\). With \(\chi=\tanh\alpha,\ w=1+A,\ p=\chi-T,\ g=e^{\alpha T}\cosh(\alpha w),\ b_*=e^{\alpha T}\sinh(\alpha w)/w\), the derivative of \(g+(p\pm2)b_*\) with respect to \(w\) is \(\alpha w b_*+(p\pm2)(\alpha g-b_*)/w\). The derivative in \(T\) is \(\alpha(g+(p\pm2)b_*)-b_*\). Thus the transfer contains \(\operatorname{diag}(-1,1)\) before the delayed derivative, and the same signs hold for the slope. The proposal Newton stopping test is irrelevant after the actual equation residual at the final midpoint is checked. The compared slope is the exact response to the previous recentered slope up to an enclosure error \(10^{-300}\). The real negative determinant is evaluated at constant mesh order. The perturbations leave the determinant below zero, the width positive and \(|T|<1.36\). In the critical scalar criterion of [InspectHorn110](InspectHorn110.md), strict convexity follows from \(6-(16+4(.62))(.958)/3>0\), and there is at most one allowed root on the negative-determinant interval. This selects the branch. At complex mesh jets one uses local inversion.

For the nonlinear inclusion, a current framed error is \(U_i e+\eta\) with delayed error \(e\), \(\|e\|\le v\). Iterate in \(\eta\) on the ball \(2E\) with \(E=10^{-285}+10^{19}(v+d)^2\). The physical displacement in either state costs at most \(2d+3000v+6E\le4000(v+d)\) by the tested inequality \(2E\le v+d\). On these perturbations the unscaled Hessians cost less than \(10^4\) each by \(4e^{5.2}(1+4.9+2)<10^4\) and the integral representation for \(b_*\). The preconditioner costs at most 3000. The two Hessian terms therefore cost at most \(3000\cdot2\cdot10^4(4000(v+d))^2<E\), with ample room for residuals and slope recentering. The contraction gain is below \(3000\cdot10^4\cdot3\cdot4000(v+d)<1/2\). The induction tests \(v<10^{-30}\) before the next step. For this larger mesh radius use the current bound \(|\alpha-\alpha_c|<1.24a_0\) to obtain \(|\chi|<.8\) and \(|e^{-4\alpha}|<.03\). The smaller illustrative perturbation estimate for \(e^{2\alpha}\) in FiniteCheck114 line 38 does not transfer directly.

The first index is 2449, odd. At an even index \(i\), the saved radius belongs to \(i+2\) and the saved local charge belongs to \(i+1\). Substitution of the same linear correction twice gives \(\|U_iU_{i+1}\|v_{i+2}+2\|U_i\|E_{i+1}+2E_i\). Taking the smaller of two valid bounds preserves enclosure even if their outward intervals overlap. The last index is unpaired. The signed product diagnostic in lines 87–92 and 128–137 does not enter the sign decision. It starts at the right with the identity, left-multiplies by the paired matrices and finishes with the unpaired \(U_1\). Its loss recursion charges the new midpoint error after each product.

**Stationary117 lines 231–235 and chain117 lines 109–170.** At the last pair set \(v=2+\chi-T,\ w=(2+\chi-G)/v\). Along the eliminated equation \(w_G=-1/v,\ w_T=w/v\). The fold numerator is \(D=v f_T+w f_w=2p(\alpha g-b_*)+\alpha b_*(p^2+w^2-4)\). Differentiating this expression gives the two partials in prefix114 lines 135–136 with the final term \(D_w w/v\) included. This verifies both columns of the stationary matrix in chain117 line 116 and the sign of the \(-F_y\) term. The true delayed state also has an error \(e_d\) in its frame. Use the estimate
\[
 Q_d=3\|H\|e_d+10^{20}(2d+3e_d)^2
\]
from [FiniteCheck114](FiniteCheck114.md), lines 64–75. In the contraction argument use **positive** \(d=10^{-160}\), so \(2d+3e_d<10d\). The extra zero-radius propagation is a center diagnostic. At \(d=0\) retain the \(3e_0\) in the square, or just use the positive-radius uniform bound. With \(e_d<10^{-240}\) the defect after preconditioning is below \(3.01\cdot10^{-236}\) on the full ball. Cauchy on lines gives gain below \(2(3.01\cdot10^{-236})/d<1/2\) on the half ball. The preconditioned center term is below \(10^{-174}\). Thus the solution lies in the half ball and the difference from the rounded prediction costs less than \(4\cdot10^{-236}\) including the \(10^{-250}\) rounding check.

Conversion uses the original, unrefined \(y^{\rm tr}\) in \((h/\epsilon)(y^{\rm tr}-y_{\rm pred})/2\). The trial polynomial already contributes \(B_n^{\rm tr}\). The stripped correction at order \(n-1\) is scaled by \(a_0^{1-n}\), with uncertainty safely covered since \(1.001/2<1\). The loop uses the reversed phase only from 3 onward. A first failure at 50 would exit with \(j=50\) and be rejected by the final guard. The direct inequalities at 50 are stronger evidence than the abbreviated zero-centered display. This yields the lower bound 51. No phase information at 51 is obtained.

### A reproducibility defect and its repair

The verified implication uses the *same* decimal polynomial for the chart and the final correction. Chain117 lines 171–178 bind the chart digest, but lines 158–163 reload the trial independently. An in-memory counterexample adds \(10^{99}\) to just trial entry 49 after the chart is made. The trajectory, correction and all numerical guards up to output are unchanged. The new reported \(B_{49}\) then exceeds \(10^{98}\) and still passes the positive test there, with the explicit \(B_{50}\) comparison unchanged. The chart already contains the old contribution. This counterexample concerns the standalone checker with mismatched inputs. The archived trial and factory inputs are preserved and agree.

The [additional test](../computations/bridgeaudit118.py) pins both input hashes and reconstructs the gauge relation through 62, checking
\[
 \log(\ell_*/\ell)+\beta\log(h/\epsilon)-h y^{\rm tr}/2-B^{\rm tr}=0 .
\]
It also checks \(1+h\sigma=2\beta\) and the stripped logarithm. These are interval consistency checks on independent combinations, with exact identities supplied by the formulas. The altered trial fails this check. For regeneration the source data are required, including the trial. No long factory was replaced by a zero-overlap assumption.

## 4. Theorem 166 and a larger-radius enclosure

**Stationary117 lines 247–257 and Bridge117 lines 67–79.** Use the following two choices. \(D,U,C\) denote respectively the mesh radius, spatial radius and chart bound in Theorem 164. The independent spatial disk used to estimate the degree-641 residual has radius \(v\).

| Case | \(M\) | \(r\) | \(D\) | \(U\) | \(C\) | \(v\) | \(H_J\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Edition 117 |131072| \(2^{-24}\) | .002 | .010 | .050 | .009 | \(10^{-90}\) |
| Enlarged |39000| \(2^{-22}\) | .005 | .014 | .068 | .013 | \(10^{-76}\) |

In either case take \(a=rM/j\) on \(j\ge M\), fixed \(a=r\) on \(J\le j\le M\), and \(H_j=H_J(J/j)^9\exp[-6500r(j-J)]\). The far chart works for every \(K\le248\), since \(p=320\) and \(p-K\ge72\). The fixed intermediate stage uses no change of radius and hence needs no \(K\)-dependent loss. The larger \(M\) of the first row has no special arithmetic role. Both choices meet \(Mr<.00935\). For either case the added Cauchy cost on .23 and .04 for the first 139 degrees is bounded as in Part 1, below \(10^{-90},10^{-160}\) respectively. The far part from degree 140 on at \(1.1/\sqrt j\) costs at most
\[
 \frac{C}{1-r/D}\left(\frac{1.1}{U\sqrt j}\right)^{140}<10^{-51}/j .
\]
On the independent \(v\) disk \(|w-1|\le .001\) is invariant and \(v/\sqrt{.999}<U\). Thus the same proof controls the far tube.

At the join use the same exact time polynomial. For \(s=1.02/\sqrt M\) the difference between the two polynomial states costs at most
\[
 Z=(s/.23)^{140}+\frac{C}{1-r/D}\left((r/D)^{63}+(s/U)^{270}\right).
\]
The first term uses spatial orders 140 to 269 through mesh degree 62. The second overestimates the remaining mesh orders and neglects no term above 269 through 641. At \(M\), \(\|P(0)^{-1}\|<3\) since \(P(0)=P_f\operatorname{diag}(1/\chi_c,1)\) by the critical pencil. The linear frame varies by at most \(12s\). Thus \(\|P(s)^{-1}\|<10\) at either join. The scalar tests give \(10(Z+3W_M)<H_M\). In the enlarged case \(Z<8.06\cdot10^{-119}\), \(W_M<1.70\cdot10^{-244}\) and \(H_M>3.83\cdot10^{-112}\).

The sharper transfer bound times \(H_{j+1}/H_j\) is at most \(1-1/j\) by the fixed-radius inequality. For \(l=139\),
\[
 \log(j b_j/H_j)=\mathrm{constant}-60\log j+6500rj
\]
is convex, so the larger endpoint bounds the ratio. The endpoint checks cover \(10^6 b_j<.01 H_j/j\), including the force. The fixed stage therefore reaches \(J\) with framed error \(H_J\) in each case.

**Stationary117 lines 259–264 and Bridge117 lines 102–134.** For the old case the key tail factor is \(2^{-378}\). It multiplies an absolute coefficient norm at \(a_0\) for the full expression. A bound only in the quotient through 62 would be insufficient, as would an unadjusted supremum bound. For the latter include \(1/(1-r/a_0)\) by Cauchy. The proof below supplies explicit full-expression estimates for the more demanding enlarged case. The same estimates with the smaller factor justify the old argument. The large disk controls polynomial centers and expressions evaluated there. It is never assumed that the infinite physical solution is analytic throughout that disk.

### Terminal affine error

Use \(K=248\), \(r=2^{-22}\), \(\tau=(r/a_0)^{63}=2^{-252}<1.39\cdot10^{-76}\), a position and fold ball of radius \(d=10^{-39}\), and the centers and slopes of the first verified trajectory padded by zero. The degree-139 terminal polynomial at \(|\epsilon|\le a_0\) remains bounded by two for position shifts of norm at most \(1/2\). Indeed the excess mesh orders there at spatial radius .021 cost at most
\[
 \frac{C}{1-a_0/D}(.021/U)^{139}(a_0/D)^{63}<10^{-120}.
\]
For the low orders use the verified .23 bound, and the large time root still obeys \(|s_J|\le1.02/\sqrt J\). The high mesh part of the terminal value at \(r\) costs at most \(2\tau/(1-r/a_0)\). For the slope use Cauchy in the position, paying at most twice that amount times \(d\). This gives less than \(3\tau\) together. On the low slots the omitted spatial powers cost \((1.02/(.23\sqrt J))^{140}<10^{-146}\), and the same Cauchy argument controls the slope. Together with rounding and the small time residual this costs below \(10^{-140}\).

For the quadratic term one can apply Cauchy directly on the radius \(1/2\) position ball in the jet algebra at \(r\). On this ball the actual degree-139 polynomial state costs below two, by its .23 estimate. Thus the remainder costs at most \(8d^2/(1-2d)<9d^2\). The total terminal error after conversion to the finite frame is below
\[
 9H_J+3(3\tau+10^{-140}+9d^2)<4\cdot10^{-74}.
\]

### Regular inverse and transfer bounds

A bar denotes padding an exact low-degree quantity, a tilde reevaluation in the larger algebra at the padded centers. The full absolute coefficient estimates at \(a_0\) are legitimate for \(\alpha\), \(\chi\) and \(e^{-4\alpha}\) by the parameter disk bounds and the same elementary exponential estimates as before. With state components below 2, \(|w|\le3\), the removable integral eliminates any large-radius inverse of \(w\). The hyperbolic factors and their first two state derivatives cost at most \(e^5\). The two residual equations together cost less than \(10^5\) and each first derivative matrix less than \(10^5\) in the absolute coefficient norm. This includes the delayed exponential prefactor. Their low-degree projections agree exactly with the formulas of the checked orbit.

Write \(I=(C')^{-1}\) in the low algebra. The product \(\bar I\widetilde C'\) has low projection equal to the identity, while its high part costs at most \(10^8\tau\). Thus \(\|\widetilde I\|<1001\) and \(\|\widetilde I-\bar I\|<1001\cdot10^8\tau<10^{-64}\). For the signed transfer \(\widetilde U\), substituting \(\bar I\) and using the full bound before projecting costs at most
\[
 9\cdot10^{-64}\cdot10^5+9\cdot10^8\tau<10^{-57}.
\]
This bounds \(\|\widetilde U-\bar U\|\) and gives \(\|\widetilde U\|<1001\). In the two-step product, each of the changes costs below \(1001\cdot10^{-57}\), and the projection error of the product of padded matrices is bounded even by \((9\cdot10^8)^2\tau\). Consequently
\[
       \|\widetilde U_i\widetilde U_{i+1}\|
       \le\|U_iU_{i+1}\|_{a_0}+10^{-16}.
\]
This argument tests the original equations and their differential at the padded proposals. No extension of a Newton iteration to the whole large disk is needed.

The equation residual at a padded proposal costs at most \(10^{-300}+10^5\tau\). The slope equation residual before inversion costs at most \(10^{-295}+4\cdot10^5\tau\), using two slope norms below 2 and the low recentering error times the low Jacobian bound. This residual is multiplied by the position perturbation, which is essential. In the old case the same reasoning with \(2^{-378}\) puts each unpreconditioned residual below \(10^{-105}\) and the combined preconditioned contribution below \(10^{-96}\). The old charge \(10^{19}(v+d)^2\) dominates the two Hessians as in Part 3. Thus its paired allowance \(10^{-77}\) and final site-one bound \(2\cdot10^{-57}\) stand.

### Enlarged propagation

In the enlarged case write \(c_i\) for the **old printed recurrence** at even indices, and \(q=4\cdot10^{13}\). Use \(q c_i\) as the new even allowance. The starting test above gives \(q c_J=4\cdot10^{-74}\). Every \(c_i<10^{-60}\), and critically the last paired value is \(c_2<4.964\cdot10^{-63}\) by [the chain transcript](../computations/chain117.log). Put \(A=10^{-67}\). If the local charge is at most \(2A\), each intervening odd allowance is below
\[
             1001q\cdot10^{-60}+2A<2\cdot10^{-43}.
\]
For the local induction take \(v\le2\cdot10^{-43}\) as the current delayed allowance. In a ball \(2A\) for the new local remainder, the physical displacements are bounded by
\[
              2d+3003v+6A<3d .
\]
This separates the position term from the transported state term. The preconditioned correction costs no more than
\[
 3003\left(10^5\tau+10^{-300}
        + d(4\cdot10^5\tau+10^{-295})+2\cdot10^4(3d)^2\right)<A.
\]
Its gain is below \(3003\cdot10^4\cdot3\cdot3d<1/2\). Thus the local test closes. The paired forcing costs \(2(1001+1)A<q\,10^{-77}\), proving the claimed even recurrence. The final unpaired step from \(c_2\) yields a site-one framed error below \(2.1\cdot10^{-46}\).

### Last pair and extraction

For clarity on the denominator in Bridge117 line 128, let \(v=2+\chi-T_c\) at the fold and use the padded low inverse. The full norm of \(v\) at \(a_0\) is below four, so the product error costs at most \(4\tau\). The difference of the inverse from its padding is below \(5\tau\). The numerator \(2+\chi-G\) has norm below 16 because \(|G|\le2.8\cdot2+3\cdot2\). Thus the difference of the width from its low padding is below \(16(5+1)\tau<100\tau\), with one additional tail for product projection.

Here are explicit loss bounds for the residual and Jacobian. In the formula for the pair take the width and the denominator inverse as separate inputs, replacing both by their low paddings first. Evaluate \(D\) using the polynomial formula in \(p,w,g,b_*\) of Part 3. For \(w\)-derivatives of \(b_*\) differentiate the integral. At \(a_0\), the padded width costs below 2.1, \(T_c\) below 1, and the padded denominator inverse below one. On additional independent perturbations of radius .01 of the width and inverse those costs remain below 2.2, 1.1 and 2. With \(|p|<1.9\), all current hyperbolic factors and their first derivatives cost below 28. The fold expressions \(f,D,f_w,D_w,D_T|_w\) then cost below \(10^4\) each. The width elimination multiplies the first derivatives by at most \(1+2+2(2.2)\). The delayed Jacobian costs below \(10^5\), and the stored position slope below 2. Hence the residual, the derivative \(H\) in the delayed state and the stationary matrix all cost below \(10^{14}\) as analytic expressions at the padded inputs, including these perturbations. Their low projections coincide with the old data. At \(r\), projection therefore costs at most \(10^{14}\tau\). For replacement by the actual width and inverse, Cauchy on the .01 perturbation disk in their joint direction charges at most \(2\cdot10^{14}(100\tau)/.01\). Thus \(10^{28}\tau\) covers all three differences with ample slack. This gives \(\|H\|<1001\) and, by testing the padded inverse of the stationary matrix against its true matrix including the product tail, stationary inverse norm below 11. In the old case these explicit estimates even give a loss below \(10^{-90}\).

Use \(e=2.1\cdot10^{-46}\). Including the centered residual, the entire nonlinear error about the lifted affine model costs at most
\[
       3003e+10^{20}(10d)^2+2\cdot10^{-48}
\]
by the same Cauchy bound on the folded variables and \(10^{-175}+10^{28}\tau<2\cdot10^{-48}\). After multiplication by 11 this is below \(10^{-41}\). Cauchy on lines at the half ball gives gain less than \(2\cdot10^{-41}/d<1/2\) and strict invariance. The selected physical position is therefore within \(10^{-41}\) in the degree-248 sum norm at \(2^{-22}\) of the padded low position. Selection uses the very same scalar solution and the triangular uniqueness argument in Part 2. For the old radius with \(d=10^{-50}\) and \(e=2\cdot10^{-57}\), its corresponding unpreconditioned cost is below \(10^{-53}\), justifying the original \(10^{-50}\) conclusion.

Finally the position proposal has degree at most 62. For \(k=n-1>62\), the norm contribution to order \(k\) in \((h/\epsilon)y_c\) is at most \(2r^{k-62}\) by the position norm below two. For \(n=229,230\) this gives
\[
 |S_{n-4}|\le s_n\frac{w_n}{b}10^{-41}r^{1-n}+40.
\]
Here the factor \(1/2\) absorbs the stripped log norm 1.001 and the polynomial remainder, and \(s_n U_n^*/b\) has absolute value below 40 by the [gauge transcript](../computations/gauge117.log). The outcome is below \(6.885\cdot10^{1316}\) and \(2.522\cdot10^{1322}\) respectively. These improved enclosures are still of no use for deciding the comparisons near \(-174\) and \(-94\).
