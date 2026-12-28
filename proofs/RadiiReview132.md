# Extending the spatial and alias radii

[Sector computation](../computations/sector132.py) · [Sector transcript](../computations/sector132.log) · [Alias computation](../computations/alias132.py) · [Alias transcript](../computations/alias132.log) · [Earlier audit](RefinedReview132.md)

I checked the changes against [the Cramer equations](ChartReview118.md), [the fixed denominator majorant](Wide118.md), [the orbit comparison](Orbit118.md), Sections 625–627, 638–643, 660–661, 678, 788–789 and [the three-terminal construction](Alias130.md). The changes pass under the same analytic, identification and numerical-library assumptions. Both charges are independent of any newly measured signs.

## 1. The degree-2001 majorant

In the sector calculation the local symbol \(h\) is \(\log(1-\epsilon)/2\), including the half and the opposite sign from the time variable. With \(z=-e^h,\ q=z^{n-1},\ x=zq\), the exact leading row is \((P,Q)=(2+c+(2-c)x,x-1)\). The determinant is \(\Delta_0(1-q)(1-rzx)\) with \(r=e^{-4\alpha}\). Thus the sector denominator
\[
 d_*(1-r_*|xz|)|1-q|
\]
is a lower bound using \(0<d_*\le|\Delta_0|\) and \(r_*\ge|r|\) from the rate boxes. The first factor in the determinant depends on \(n-1\), the second on \(n+1\). Confusing those two powers would invalidate the computation.

The real interval \((2i+1\pm1)/(2N)\) times \(\pi\) covers the closed arc from \(i\pi/N\) to \((i+1)\pi/N\). Conjugation supplies the other half. For \(e=.012443(100D)+10^{-7}\) we have \(|\alpha-.957504|\le e\) on this circle. Along the intervening segment \(|\cosh(\alpha)|^2\ge\cos^2 e\). Integration gives \(|c-\tanh(.957504)|\le e/\cos^2 e\). The extra cost in \(P\) is this quantity times \(|1-x|\), with a common perturbation of the two coefficients. No choice of angle of best phase is assumed.

Write \(V_0,V_1\) for upper bounds for \(|Q/\Delta|, |xQ/\Delta|\), and \(W_0,W_1\) for the corresponding bounds involving \(P\). These are the four entries returned by the sector loop, each optionally decreased by the older independent full-circle estimate. Let \(B_-,B_+\) majorize the nonlinear terms of the two hyperbolic rows with the delay factor \(|r|\) included in \(B_+\) and the spatial factor \(|x|\) left out. The first nonlinear residual is \(Q[AT]_n\). The two Cramer bounds therefore read
\[
 \begin{aligned}
 |A_n|&\le V_0 B_-+V_1B_+
      +(V_0|v_0|+V_1|v_1|)[|A||T|]_n,\\
 |T_n|&\le W_0 B_-+W_1B_+
      +(V_0|u_0|+V_1|u_1|)[|A||T|]_n .
 \end{aligned}
\]
Here the usual spatial weights are understood. In particular the mixed term in the center bound uses \(V\), not \(W\), because its numerator is \(UQ[AT]_n\). The integer arrays and the separate quadratic, cubic and higher order charges give these formulas. The original all-circle determinant and pole tests remain necessary inside the disk. The angle subdivision is only used to majorize values on the boundary. Removability of the regular chart justifies the maximum principle after composition.

The resulting caps are below .207 at mesh .0028 and spatial .03085 through 2001 and below .181 at mesh .006 and spatial .036 through 870. Only the first uses the new sector multipliers. The conservative .216 bound in the alias computation follows directly from .207 on the larger spatial radius.

## 2. The replacement through frequency 308

For \(j\ge M\) use the independent residual disk .03083. The elementary bounds in the sector script keep the shift in the .001 disk with gain below .002 and delayed argument below .03085. Evaluation at the actual mesh radius \(a_j=J/(4096j)\) costs less than \(.207/(1-a_M/.0028)<.22\). This permits the normalized bound 100. Vanishing through degree 2001 gives \(100q_j/.70\) in the mesh algebra with \(q_j=(1.155/(.03083\sqrt j))^{2002}\). The independent radius is never used to bound a transfer derivative.

To obtain \(1+5/j\) on the whole half-line, use the Section 626 signed subtraction at each fixed current argument as in Section 678. In the mesh algebra the critical transfer costs \(1+2.4(1.187)^2/j\). The common rate perturbation is at most \(1.24a_j\), and the state and shift charges from the orbit comparison apply with \(j\) in place of \(J\). The linear charges multiplied by \(j\) are constant upper bounds and the quadratic remainder multiplied by \(j\) decreases. Thus the increase is at most \(1.75a_j+.05/j\). This calculation uses only local radii and the existing error tubes and also applies at \(j\ge M\). For an averaged block along a continuation segment the first-order rate term is common, so integration preserves the cancellation. The delayed jet still pays \((1+1/j)^k\) for the change of norm.

The orbit tube proportional to \(j^{-320}\) now has relative gain at most \((1+1/j)^{-7}\le(1+7/j)^{-1}\le1-6/j\) through \(k=308\). This uses \(7(J-6)>6J\). The old forcing costs below .0006 in these units per \(1/j\). Thus creation of the original orbit, uniqueness and convergence from infinity still work. The separate dyadic identification uses \(309<320-8\), so it still gives the selected physical jet. Simply changing the common finite transport exponent without rebuilding the infinite orbit comparison would leave a gap here.

For the second barrier \(2j q_j\) the exponent is \(1000-k-5\ge687\). The gain is at most \(1-600/j\), paying \(1200q_j\) against \(200q_j/.70\). The old \(O_M(j^{-320})\) term vanishes upon homogeneous transfer back to \(M\). On the common segment down to \(J\) the product is at most \((M/J)^{k+5}\). Pay \(2(k+1)(1.5\cdot10^{10})/.81<1.15\cdot10^{13}\) for the full stationary fixed point. Only the final projection can use the single-coefficient factor \(18(88008)/.81\) as in Section 789. The resulting replacement prices at 307 and 308 are below \(5.48\cdot10^{-7}\) and .001244 respectively.

## 3. The three new alias estimates

The two smaller mesh radii stay at 1.22 and .977. On the independent spatial circle .0398, the displacement test puts the shift inside radius .005. The gain test on the larger .01 ball is valid there, and \(.0398/\sqrt{.995}<.040\). This concerns the normalized residual alone. At the actual arguments retain the six partial derivative tests on .024. The middle-disk transfer product is unchanged. Using the new spatial ratio in the sum of injected errors gives physical error below \(2.934\cdot10^{-138}\), hence projected error below \(7.75\cdot10^{-133}\).

On the smallest disk the split is now at 870. The powers from 642 through 870 use \(.181/(1-x/.006)<.19\) at .036, and 871 through 2001 use \(.216/(1-x/.0028)<.237\) at .0305. The frame costs four, so .76 and .95 suffice. Ordinary residuals above site 18000 use the .0398 comparison. Below that site use the difference alone at a common prescribed position. The resulting converted discrepancy is below \(9.84\cdot10^{-225}\), with projected error below \(8.66\cdot10^{-220}\).

The disk 1.62 is used only for the problem terminating at \(J\). Its argument is below .02526. This lies outside the transfer derivative box, which is harmless here because the terminal chart is inserted directly.

## 4. Why the sharper reference derivative is available

For the product tail of Section 640 only, bound \(D\mathcal L(0)\) at \(R=2r\) in the maximum norm. The input direction has norm at most one, hence each lower physical component varies by at most three. The old held bounds, extra rate disk, and denominator bound 1.6 remain valid. The removable integral for \(\sinh(\alpha w)/w\) bounds it and its first two width derivatives by \(e^{|w|}\), using \(|\alpha|<1\). For \(f_\pm\) the bracket has cost at most \(1+.8+2+1.1=4.9\) times the exponential. A center derivative can add one and a second center derivative at most two in total. First and second partials thus cost at most six and seven times the exponential, respectively.

* The first ordinary row costs at most \(3\cdot2(2.8+1.1+2.1)\) and the second \(3\cdot2\cdot6e^{3.2}(1+.03)\). Preconditioning multiplies by at most 3000, leaving both below \(10^7\). The preconditioner is held fixed under the state derivative.
* For the terminal reference row the retained chart costs at most one on the position disk .001. Cauchy and the constant inverse frame give \(1+3(1000)\).
* At the fold \(|\delta G|\le18\), so \(|\delta w|\le(18+5.2)/1.6<15\). The derivative of the first fold row includes the delayed row contribution and costs at most \(16\cdot6 e^{6.3}+.03\cdot3\cdot2\cdot6e^{3.2}\). Differentiating both coefficients and partial derivatives of \((2+\chi-t) f_T+w f_w\) gives at most \((3.9+5.2+1)16\cdot7e^{6.3}\). Both are below \(10^7\).

Consequently \(10^7\) bounds the derivative on the reference mesh circle for a unit input. Apply this bound to the polynomial representative of the inverse acting on a constant vector. Its norm is at most \(1.4\cdot10^{10}\). Cauchy now gives the product tail factor \((g/2)^{230}/(1-g/2)\) times these two costs. Keep the previous reference residual bounds for the low terms, the change of equations on the .001 ball, and the old \(1.6\cdot10^{-20}\) nonlinear derivative variation. A first derivative bound at the held state alone would not control that variation.

The large-radius right defect is below .000660, allowing the looser .001 for inversion. The projected extra charge is bounded by \(7100000\) times the maximum residual. The frozen-map contraction uses the derivative variation and the full inverse, so it still has gain below \(10^{-9}\). The large-radius cap before rounding is below \(1.30\cdot10^{-46}\). Summing the three geometric alias tails with the rounded caps gives less than \(1.76\cdot10^{-7}\) at 307 and \(3.83\cdot10^{-5}\) at 308. These are alias costs only. They leave both the remote replacement and the measured stationary errors to be charged.
