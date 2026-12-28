# A direct bound on the stationary coefficients

This is a finite algebra argument. Its inputs are the physical identifications and exact pole removal in [Regular105](Regular105.md) and [Identity-review105](Identity-review105.md), the critical frame in [Infinity100](Infinity100.md), and the physical branch argument in [InfinityCheck114](InfinityCheck114.md). The new [finite chart bound](Radius117.md) and [disk bounds](Gauge117.md) matter for the large-order conclusion. The numerical tests are in [chain117](../computations/chain117.py) and [bounds117](../computations/bounds117.py). No fitted geometric amplitude is used to validate the stationary solution.

## 1. Radii and time

Write \(J=2450\), \(M=2^{17}\), \(a_0=2^{-18}\), \(r=2^{-24}\). Use the sum norm on mesh jets, maximum component norm and maximum row sum on matrices as in [Prefix113](Prefix113.md). The independent spatial variable is \(s\). We will use the following three backwards estimates.

| Spatial degree | Mesh degree | Sites | Mesh radius at site \(j\) |
|---:|---:|---|---|
|269|62|\(j\ge J\)|\(a_0 J/j\)|
|641|228|\(j\ge M\)|\(r M/j\)|
|139|228|\(J\le j\le M\)|\(r\)|

Denote the applicable radius by \(a\). Always \(a\le a_0\) and \(ja<.00935\). The coefficient norm bounds at .002 in gauge117.log imply \(|\alpha-\alpha_c|_a<1.24a\), \(|\sigma|_a<2\). Also \(|h|_a\le 1.001a\), \(j|h|_a<.0094\), \(h=-\log(1-\epsilon)\). For \(|y|_a\le3\), solve the large time equation of Prefix113 by the same contraction. On \(|u-j|_a\le .02j\), the log norms after removing \(\log j\) cost at most .022 and .011. Put \(x=.0094\cdot1.02\). The change \(u-\log(1+hu)/h\) costs at most \(1.02j x/(2(1-x))\), by keeping the first denominator 2. The self-map bound holds at 2450 and improves thereafter. The derivative costs less than .012. Thus \(|s_j|_a<1.02/\sqrt j\). Adjacent times agree as jets when identified in the larger algebra by their constant root and the unit time derivative. Reembedding an unknown delayed error at a moving radius costs at most \((1+1/j)^K\) in mesh degree \(K\).

## 2. Chart control and the signed step

Write \(F_l=\sum_{i\le l} f_i s^i\). The computation through 269 checks the two weighted bounds of InfinityCheck114 with .23 and .04 at \(a_0\) through mesh degree 62. The latter, on the nonconstant part, is below \(.02a_0\). For degree 139 and mesh through 228 we need these bounds only at \(r\). The extra orders at spatial radius \(v\) cost at most
\[
 .05\,\frac{(r/.002)^{63}}{1-r/.002}\max(1,v/.010)^{139}.
\]
This follows by Cauchy on the individual regular coefficients and summation of their suprema in Radius117. At .23 the extra cost is below \(10^{-90}\) and at .04 below \(10^{-160}\). Use \(1+10^{-89}\) and \(.021r\) as the enlarged bounds. The same estimate on the first 139 degrees at .04 holds throughout the far regime since \(a\le r\) there. At \(|s|\le1.1/\sqrt j,\ j\ge M\), the part from 140 through 641 costs below \(10^{-66}/j\), by the .010 spatial estimate. On the independent spatial disk .010 the full chart through 641 costs at most \(.05/(1-a/.002)\).

The unit shift \(X_h(s)=-s w^{-1/2}\) has
\[
 D(w)=\frac{1+\sigma\log w}{1+h\sigma},\qquad
 w=1+(h+s^2)D(w)\operatorname{exprel}(hD(w)).
\]
On the independent disk .20 or .009 use \(|w-1|\le.1\) as in InfinityCheck114. On the smaller disk use \(|w-1|\le.001\) instead. Indeed the increment is below .0001 there and the derivative below .001. Thus the shifted argument fits .23 or .010 respectively. The two normalized block residuals on those disks are below \(10^5\), using the integral representation of the removable quotient. Since the residual vanishes through degree \(l\) by the exact chart equation, the residual at the actual state costs at most \(2\cdot10^5 b_j\) with
\[
 b_j=\left(\frac{1.02}{v\sqrt j}\right)^{l+1},
 \qquad v=.20\text{ for }l=139,269,\quad v=.009\text{ for }l=641 .
\]
In particular the geometric tail ratio is below one half on each range. The exact finite spatial equation is prior analytic input. A ball containing zero does not prove exact divisibility.

On the actual inputs \(|w-1|\le1.06/j\) is invariant. Here \(|D|\le1.001\), the exponential quotient times \(D\) costs at most 1.002, and the Lipschitz factor of the whole update is below \(2.12/j\). At a common \(w\) and \(s\) compare with the zero-mesh expression. The direct contribution of \(h\) costs \(1.002\cdot1.001a\). The denominator and exponential quotient together change the coefficient of \(s^2\) by at most \(4\cdot1.001a\) by their geometric and exponential series. The change of \(\sigma\) costs at most \(4|\log w|\) there. Since \(|\log w|\le1.06/(j-1.06)\), division by \(1-2.12/j\) gives
\[
 |w_h-w_0|\le1.03a+4.6/j^2,\quad
 |X_h-X_0|\le.012a+.000021/j.
\]
For the last bound the inverse square root derivative times \(1.02\) costs less than .53. All comparisons are at the same algebra argument.

## 3. Frame and nonlinear propagation

Compare the two states with the critical polynomial of degree 60 on the same arguments. Its derivative costs at most \(.6/.27\) in this range. Its omitted terms through the available low chart at zero mesh cost below \(10^{-12}/j\) by the spatial .23 norm. Thus either state deviation costs at most \(.05a+.00005/j\), including the shifted argument. This covers the current position too.

In the normalized blocks the derivative change in maximum row sum is bounded by \(108\) times the state change plus \(256\) times the rate change. Indeed the four pure state partials cost at most 27 each and the two mixed rate partials cost at most 128 each, as derived in InfinityCheck114. The same integral and exponential bounds apply since \(|\alpha-\alpha_c|_a<1.24a_0\). The frame costs at most 3. For the delayed frame add \(45\cdot12\,|X_h-X_0|\). Including a reserve of \(.01/j\) for the nonlinear displacements, each framed matrix changes by at most
\[
 \Delta=980a+.04/j .
\]
The critical inverse costs less than 2.5. The perturbed inverse costs less than 3. The derivative of the backward update in the frame thus costs at most
\[
 \frac{1+5.21/j+2.5\Delta}{1-2.5\Delta}
 \le1+6/j+5100a\le 1+54/j .
\]
The inequalities are also proved in [Bridge117.lean](../lean/Bridge117.lean). The reserve suffices since every tube below has physical displacement below \(10^{-70}/j\), including the delayed reembedding. The current equation has a unique small inverse by the uniform inverse bound and the derivative bounds on the tube. More explicitly start with zero force and zero delayed error, then increase both along segments. While in the tube the inverse derivative and transfer bound control the displacement by the sum of the transported input and \(6\cdot10^5 b_j\). The strict inequalities below prevent a first exit. The uniform inverse gives local extensions including a limiting point and agreement on overlaps.

For either moving regime take \(W_j=10^9 j b_j\). Here \((l-1)/2-K\ge72\). Bernoulli's inequality yields
\[
 (1+54/j)(1+1/j)^K W_{j+1}\le(1-10/j)W_j .
\]
The force consumes only \(.0006 W_j/j\). As in Parts 3–5 of InfinityCheck114 the selected physical jets lie in this tube. In detail the argument there first fixes the spatial polynomial, then allows the seed index to grow with no prescribed effective threshold. The real sector and complex dyadic estimates give an error \(O(m^{-p+8})\) on a disk of radius \(c/m\) at a fixed joining site, with \(p=(l-1)/2\). Coefficient extraction through \(K\) converges since \(p-K-8>0\). The first-order slack in the real sector is positive since \(p>6\). At arbitrarily late sites the transported truncated jets agree with the small inverse solution obtained by limits of polynomial seeds, by uniqueness on the constant branch and the invertible coefficient recursion. Equivalently start at a finite polynomial seed at \(m\) and apply the moving tube all the way to a fixed joining site. At a sufficiently late fixed site the dyadic identification gives the physical limit, independent of the smaller comparison disk because the finite jets are the same algebra elements. Propagate the closed estimates back to the stated index. No uniform analytic mesh disk for the infinite solution is asserted.

## 4. Joining the two 228-jet regimes

At \(M\) compare the two charts at exactly the same \(s_M\). The terms from 140 through 269 through mesh order 62 cost at most \((|s_M|/.23)^{140}\) in either component. The orders above 62 there and all terms from 270 through 641 are bounded together by
\[
 \frac{.05}{1-r/.002}\left((r/.002)^{63}+(|s_M|/.010)^{270}\right).
\]
Their total including the first term is below \(10^{-147}\), with \(|s_M|\le1.02/\sqrt M\). The moving error at \(M\) is below \(10^{-305}\). A bounded change to the frame costs less than ten here by the frame estimates. This fits the fixed-radius allowance
\[
 H_j=10^{-90}(J/j)^9\exp(-6500r(j-J)),\qquad H_M>10^{-128}.
\]
In the bridge there is no reembedding loss. The sharper derivative bound gives
\[
 (1+6/j+5100r)H_{j+1}\le(1-1/j)H_j .
\]
This follows by the two linear lower bounds on the exponential and ninth power and is checked in Lean. The log of \(j b_j/H_j\) is convex as a function of the real site, so the endpoint tests in bounds117 suffice to bound the normalized forcing by \(.01/j\) throughout. The far chart thus supplies the input for the fixed bridge. At \(J\) the physical 228-jet is within \(10^{-90}\) in the moving frame of the degree-139 chart, uniformly for every allowed jet argument. This is the only infinite-end estimate needed in the finite high-order calculation.

## 5. The first finite calculation

The factory in chain117.py changes the root working precision to 790 decimal digits. The raw recurrence supplies spatial degrees through \(269=2(133)+3\) in 343 mesh slots before the odd divisions. The cycle uses \(m=200\), in the auxiliary variable through precision 404, leaving 201 ordinary slots. After stripping at most 134 powers at least 67 remain. All retained series precisions are checked. The explicit normalization of the trial position is
\[
 y^{\rm tr}= \frac{2}{h}\left(\log(\ell_*/\ell)+\beta\log(h/\epsilon)-B^{\rm tr}\right).
\]
Initial scaling is at \(2^{-16}\), then divided by four per degree. Decimal balls are written with 360 digits and parsed as enclosures. The cache serves only to separate the slow factory and finite trajectory. The first 17 position terms are updated using a proposal pass. That pass is allowed to be inaccurate. The lifted position \(y_c\) is the polynomial of those new 17 entries and the remaining exact trial entries. The proposed final center at site zero is called \(T_c\).

The argument of [FiniteCheck114](FiniteCheck114.md) applies at the new order. Here are the residual and rounding details. The terminal solve uses Newton proposals and the original log equation residual. The late-time contraction bounds the root error by twice the residual. In particular for the second pass one must use the *actual* precision of this solve, not merely a cached position approximation. The derivative in the position is \(-s(1+hu)/(2(u-\sigma))\). On an additional position ball of radius \(1/2\), the terminal chart values are bounded by 2. The affine approximation in position costs below \(10^6d^2\) in the finite frame. A pre-existing error at the infinite end is uniform over this ball, so no differentiation of that error is necessary.

The regular recurrence uses the unscaled second row and frame \(P_f\) of Prefix113. Centered states, derivatives and the projected transfer \(U_i=P_f^{-1}C_i'^{-1}\operatorname{diag}(-1,1)D'_{i+1}P_f\) use the actual truncated products. After a final extra scalar Newton proposal the two equation residuals and the recentering of the coordinate slope are tested directly. Put \(d=10^{-160}\) or zero. The initial radius is \(10W_J+10^{-285}+10^6d^2\). For delayed error \(v\), use
\[
 E_i=10^{-285}+10^{19}(v+d)^2,\qquad
 e_i=U_i e_{i+1}+\eta_i,\quad \|\eta_i\|\le2E_i.
\]
The inverse and delayed derivative upper bounds of 1000, frame bounds of 3, Hessian bounds and regular-branch margins are those of the earlier proof. The inclusion \(2E_i\le v+d\), including the rounding floor on the actual propagated sequence, is checked. At every second step charge \(\|U_iU_{i+1}\|\) on the two-sites-ahead error and \(2\|U_i\| E_{i+1}+2E_i\) on the forcing. The coefficient product precedes the row norm. The alternative one-step upper bound remains available.

Both final errors are below \(10^{-240}\). At the last eliminated pair the derivative of the pair in the site-one state costs below 1000. Its variation after removing the predicted slope therefore costs less than \(3000\cdot10^{-240}+10^{20}(10d)^2\). Denote the computed stationary Jacobian by \(L_0\). Its inverse costs below 10. The centered pair residual is below \(10^{-175}\). Cauchy on the half ball makes the affine residual derivative times the inverse smaller than one half. More precisely, the affine defect after preconditioning costs at most \(10(3000\cdot10^{-240}+10^{20}(10d)^2)<3.01\cdot10^{-236}\) throughout the ball. The centered preconditioned residual costs below \(10^{-174}\), so the map preserves the half ball. The program also checks the enclosure loss in rounding the Newton prediction to its midpoint against \(10^{-250}\). Thus the position lies within \(4\cdot10^{-236}\) of the returned prediction. Conversion to the regular coefficients uses \(h/\epsilon\) with norm below 1.001 and the factor \(1/2\). The selected constant and the higher coefficients are unique in the stationary neighborhood.

## 6. The 228-jet at the finite end

We now pad the checked 62-jets of the position, centers, slopes, inverse matrices and transfers by zero through degree 228, evaluating them at radius \(r\). Padding does not preserve multiplication, so we give the cost explicitly. For an analytic expression with norm at most \(C\) at \(a_0\), its degrees from 63 on at the smaller radius cost at most
\[
 C(r/a_0)^{63}=C\,2^{-378}<10^{-113} C.
\]
For a supremum on the larger disk include \(1/(1-r/a_0)\). In low degrees the identities are exactly those of the checked algebra. In particular a padded approximate inverse of norm at most 1000 can be tested by its product against the actual derivative without inverting anything on the larger disk.

At the terminal use the degree-139 polynomial on the entire complex mesh disk \(|\epsilon|\le a_0\) with the padded position. For this assertion the excess over the tested degree 62 at spatial radius \(1.02/\sqrt J<.021\) costs at most
\[
 .05(2.1)^{139}(a_0/.002)^{63}/(1-a_0/.002)<10^{-120}.
\]
The same time contraction holds on the disk for positions within \(1/2\) of the substituted polynomial. The omitted low-jet spatial terms 140 through 269 at \(J\) cost below \(10^{-140}\). Cauchy in position gives the same estimates up to a factor of four for the derivative. These bounds, the high-degree padding cost, and the uniform bridge error of \(10^{-90}\) put the lifted terminal affine error below \(10^{-87}\) in the finite frame on a position ball \(d=10^{-50}\).

For clarity, here is a generous padding budget for a regular site. On the larger radius, the proposed state components cost at most 2 each and the slopes at most 2. Use the integral representation for \(\sinh(\alpha w)/w\), so no large-disk inverse of the width is needed. With \(|w|\le3,|\alpha|<1,|\chi|<.8\), the exponentials in the integral and in \(g\) cost at most \(e^5\). The two equation rows and the first derivative matrices cost less than \(10^5\). A padded inverse times the exact current derivative has high part bounded by \(10^8\cdot10^{-113}\), while its low part is the identity. Hence the true inverse differs from the padded one by less than \(10^{-100}\) at \(r\). Products for the transfers and two-step transfers then imply
\[
 \|\widetilde U_i\|\le 1001,\qquad
 \|\widetilde U_i\widetilde U_{i+1}\|\le
       \|U_i U_{i+1}\|_{a_0}+10^{-16}.
\]
Indeed a single transfer product before the reduction costs at most \(9\cdot10^8\), and even its square times \(2^{-378}\) is below \(10^{-95}\). The residuals of the original equations and those of the differentiated equations evaluated at padded centers and slopes cost less than \(10^{-105}\) before inversion. This argument tests the implicit slope equation, so it does not require analyticity of a computed Newton path.

At the smaller radius the same local inclusion proof applies with rounding floor \(10^{-96}\). The inverse and transfer bounds can increase by \(10^{-16}\) over the old bounds. There is ample margin in the \(10^{19}\) Taylor allowance, which already exceeds \(3003\cdot 10^4\,(4010)^2\) by four orders. At the paired sites use the recurrence
\[
 c_J=10^{-87},\qquad c_i=(\|U_iU_{i+1}\|_{a_0}+10^{-16})c_{i+2}+10^{-77}.
\]
It is checked that \(c_i<10^{-60}\). A single intervening step thus costs below \(2\cdot10^{-57}\), and the two forcing terms together cost less than \(10^{-77}\) since \(2(1001+1)(10^{-96}+10^{19}(10^{-50}+2\cdot10^{-57})^2)<10^{-77}\). Stop at site one with the unpaired bound.

At site zero use the same padding test for the eliminated width. The inverse of \(2+\chi-T_c\) can be padded first and verified by multiplication, since its old norm is below one. The padded width and Jacobian are valid to an error below \(10^{-90}\) at \(r\), by the same product bounds and the exponential series on a ball of width below 2.2. More explicitly the padded denominator inverse has product error below \(5\cdot10^{-113}\). The padded quotient thus differs from the true quotient by less than \(10^{-110}\). On these polynomial centers the first two derivative matrices of the eliminated pair are bounded by \(10^{20}\), even if one charges a factor \(10^3\) for each of two input matrices before taking the high tail. The stored low-order inverse of the stationary matrix therefore still costs below 11 after lifting. With the site-one bound, the full residual after subtracting the affine terms is below \(10^{-53}\) on the position and fold ball of radius \(10^{-50}\). Indeed the state contribution is below \(3003\cdot2\cdot10^{-57}\), the quadratic contribution below \(10^{20}(10d)^2\), and the low constant residual below \(10^{-175}\). Cauchy on lines gives contraction on the half ball after preconditioning. This proves
\[
 |\Omega_*(-\log(1-\epsilon))-y_c|_{r,228}\le10^{-50}
\]
in the time convention of Section 420. The inclusion is for the selected physical germ by the inverse and late-time arguments above. It does not presume convergence of its whole formal expansion.

Since \(y_c\) has degree at most 62, the coefficient of degree 228 in \((h/\epsilon)y_c\), after multiplication by \(r^{228}\), costs below \(2r^{166}\). The true position error contributes at most \(1.001\cdot10^{-50}\). Applying the factor \(1/2\), the sign change \(Z=-\epsilon\), the scale \(w_{229}/b\), and the subtraction of \(U_{229}^*/b<40\) now gives
\[
                         |S_{225}|<2\cdot10^{1445}.
\]
This is a direct finite bound, but it is much too wide to decide the comparison near \(-174.0755241\). The main loss is dividing a common jet error by \(r^{228}\). Neither of the two stationary sign constraints is inferred from this enclosure.

## 7. An unsuccessful trial and the final choice of radius

An earlier trial took \(d=10^{-133}\) with the same centers, \(W_J\), equation checks and rounding floors. It was rejected. The center error at site one was about \(5.96116\cdot10^{-241}\), but the error over that whole position ball was about \(2.68205\cdot10^{-232}\), which failed the proposed \(10^{-235}\) limit. The calculation also showed a very small residual at the stationary center, about \(7.74028\cdot10^{-189}\). It is therefore reasonable to test a much smaller radius. A radius is legitimate only when tested against the preconditioned residual and nonlinear defect as in Part 5.

For reproduction with the present cache, substitute the exponent \(-133\) in the definition of radii. The center and trial trajectories are independent of that number. The first error guard at site one should then reject the calculation. The final code instead runs at \(-160\) and demands the stronger bounds above, including the midpoint test. The selected radius is still much larger than the preconditioned residual.

The cached chart has 12,529,354 bytes in the recorded environment. The verifier checks its digest before using any coefficients. A single changed decimal digit was rejected, as was substitution of the older gauge file. Digest verification only protects the identity of the input. To construct the input from the defining equations run `python -B chain117.py chart rebuilt-chart.json` in the computations directory. A byte mismatch from another arithmetic environment requires renewed comparison, even when its intervals also enclose the same exact values.

The final run gives both propagated errors below \(5.962\cdot10^{-241}\), a center residual below \(7.741\cdot10^{-189}\), and a last paired allowance below \(4.964\cdot10^{-63}\). The check on \(B_{50}\) uses direct comparisons with \(-7.1\cdot10^{30}\) and \(-4.3\cdot10^{30}\) on the actual interval. A short Arb string for an interval with few relative bits may round its displayed center to zero and expand the displayed radius. That abbreviated display is insufficient to see the sign. The separate inequalities operate on the original ball. No sign conclusion at 51 is claimed.
