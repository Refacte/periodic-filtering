# The selected terminal state on a larger mesh disk

[Spatial coefficients](Wide118.md) · [Local inequality checks](../computations/local118.py) · [Earlier dyadic identification](InfinityCheck114.md) · [Continuity of the stationary branch](BridgeReview118.md)

This argument replaces the very small uniform bound on the product of the site and radius by a bound of .6. The degree here is fixed. There is no assumption that the physical series converges.

## Claim

Use the complex algebra modulo \(\epsilon^{230}\), with the weighted sum of absolute coefficients at mesh radius \(a_j=rJ/j\), \(J=2450\), \(r=2^{-12}\) or \(2^{-14}\). All norms below are these norms unless a spatial coordinate is specified. For pairs take maxima, and for matrices take maximum row sums of entry norms. Let \(y\) be a position polynomial with norm at \(J\) at most three. Write \(F_l(s)\) for the polynomial in the regular spatial chart through degree \(l\), with the exact mesh coefficients as in Section 420. For the selected orbit \(x_J(y)\) one has
\[
 \|P(s_J)^{-1}(x_J(y)-F_{269}(s_J))\|<10^{-58}
\]
uniformly on this ball. Here \(P(s)=P_0+sP_1\) is the critical moving frame of [Infinity100](Infinity100.md). Holomorphy in the interior of the position ball is included. The earlier, separate identification of the regular chart and of the physical germ underlies this assertion.

## 1. The time equation in exponential coordinates

Put \(h=-\log(1-\epsilon)\), \(a=a_j\). Then \(ja<.6,\ j\|h\|\le ja/(1-a)<.599\). The absolute coefficient bounds of [Gauge117](Gauge117.md) at .002 give
\[
 \|\alpha-\alpha_c\|\le1.24a,\qquad \|\sigma\|<2 .
\]
Use
\[
 v=j+y+\sigma\log(v\operatorname{exprel}(-hv)),\qquad
 u=v\operatorname{exprel}(hv),\qquad s_j=(-1)^ju^{-1/2}.
\]
This is the same time equation with \(v=\log(1+hu)/h\). Every divided expression is taken after analytic removal at zero. In \(\|v-j\|\le.02j\) set \(t=.611/2\). Then \(\|hv\|\le.611\). Factor the exponential quotient into \(e^{\pm hv/2}\operatorname{sinhc}(hv/2)\), where \(\operatorname{sinhc}(z)=\sinh(z)/z\). The nonconstant increment about 1 in the second factor costs at most \(\operatorname{sinhc}(t)-1\), strictly below 1. These series determine the branches by continuation from zero. The self-map estimate is
\[
 3+2(\log j-\log(.98)+t-\log(2-\operatorname{sinhc}(t)))<.02j .
\]
After division by \(j\) the left side decreases on the range. The logarithmic derivative of \(v\operatorname{exprel}(-hv)\) with respect to \(v\) is \(1/u\). Thus
\[
 \|s_j\|\le j^{-1/2}
 \left(\frac{e^t}{.98(2-\operatorname{sinhc}(t))}\right)^{1/2}
 <1.187/\sqrt j,\qquad \|\sigma/u\|<.0012 .
\]
The bound on the square root uses the binomial majorant separately in each inverse square root factor. This gives the unique large root and analytic dependence on \(y\).

At adjacent sites the shift is \(X_h(s)=-s w^{-1/2}\) with
\[
 D=(1+\sigma\log w)/(1+h\sigma),\qquad
 w=1+(h+s^2)D\operatorname{exprel}(hD).
\]
It follows either by subtracting the time equations or by the formal shift identity at zero. The scalar constant identifies the large branch, and the nonzero time derivative determines higher coefficients uniquely. Norms of the delayed errors have to be changed between sites even though time jets agree as algebraic elements.

On \(\|w-1\|\le2.02/j\), the estimates \(\|D\|<1.0022\), \(\|D\operatorname{exprel}(hD)\|<1.003\) prove invariance. The derivative is bounded by \(4.1/j\) using \(\exp(hD)D_w\). At the same \(w\) and \(s\), the change from \(D\operatorname{exprel}(hD)\) at zero mesh costs at most \(4\|h\|+4\|\log w\|\). This uses the geometric series in \(h\sigma\), the bound \(\|\operatorname{exprel}(z)-1\|\le\|z\|e^{\|z\|}/2\), and \(\|\sigma-\sigma_c\|\le4\). After absorbing the contraction, the estimates are
\[
 \|w_h-w_0\|\le1.02a+12/j^2,\qquad
 \|X_h(s)-X_0(s)\|\le.013a+.0001/j.
\]
Both spatial arguments have norm below .024, by the preceding upper bound divided by \(\sqrt{1-2.02/j}\).

## 2. State comparison and residual

The [new spatial calculation](../computations/wide118.py) gives the sum of separate component suprema below .207 for mesh .007 and spatial .040 through 641. Thus the exact chart through this degree, at the indicated mesh norm, costs at most \(.207/(1-a/.007)\) on .040. Its terms of mesh order 63 and above there cost at most
\[
 .207(a/.007)^{63}/(1-a/.007)<10^{-92}.
\]
The absolute nonconstant mesh contribution through spatial degree 269 and mesh order 62, evaluated at .024, is bounded using the original coefficient enclosures at the new radius. With the high orders added it costs below \(.02a\) by scaling from the larger \(r\). Spatial terms 270 through 641 at an actual argument cost less than
\[
 \frac{.207}{1-a/.007}\left(\frac{.024\sqrt J}{.040\sqrt j}\right)^{270}.
\]
The factor \(.024\sqrt J\) covers the shifted argument in the stronger norm at the current site, by the shift bound. At critical mesh the terms 61 through 269 cost below \((.024\sqrt J/(.23\sqrt j))^{61}\) by the original checked chart norm at .23. The sum of these last two estimates is below \(10^{-40}/j\) by checking at \(J\), then scaling. Thus for either input the difference from the degree-60 critical polynomial at the corresponding critical argument costs below
\[
 .052a+.001/j ,
\]
since its derivative norm costs at most \(.6/.27<2.23\) by \(k(.024/.27)^{k-1}\le1\) and the delayed argument has changed as above. All state components have norm below .054.

For the residual work in the independent scalar spatial disk of radius .038. The ball \(\|w-1\|\le.01\) is invariant with derivative below .004, by the same shift formula with \(\|s\|=.038\). In particular \(\|X_h\|<.040\) there. The normalized blocks have residual bounded by \(10^5\), using the integral representation of \(\sinh(\alpha W)/W\) and the chart bound. The equations vanish through degree 641 by the exact regular spatial identities. Analytic coefficient bounds in this independent disk now give a residual at \(s_j\) of at most \(2\cdot10^5 b_j\), where
\[
 b_j=\left(\frac{1.187}{.038\sqrt j}\right)^{642}.
\]
Here the geometric ratio is below .632. To justify the factor two, use the maximum principle after dividing the analytic residual by the spatial power, then evaluate the remaining series in the algebra with the geometric factor \(1/(1-.632)<3\). The block bound \(10^5\) may be replaced by \(10^4\) even before this division. In detail \(\|\alpha\|<1,\ \|\alpha^{-1}\|<1.06,\ \|\chi\|<.8,\ \|W\|\le1.22,\ \|T\|\le.22\) give exponential and removable quotient bounds below 5 and each normalized row below 100. This leaves the displayed residual allowance with slack.

## 3. Direct differentiation in a Banach algebra

Keep the normalized rows, with the second row divided by \(\alpha^2\). With \(Q=C'P(s), V=B'P(X_h(s))\) for the current and delayed terms as in Infinity100, the derivative of the solve is \(-Q^{-1}V\). Here \(B'\) includes the negative sign of the second delayed row. At the critical polynomial, write the corresponding matrices as \(Q_c,V_c\). The estimate at the common input \(s\), before any change of radius, is
\[
 \|Q_c^{-1}\|<1.1,\qquad \|Q_c^{-1}V_c\|\le1+5\|s\|^2.
\]
For the first inequality the checker repeats the determinant and adjugate estimates through degree 419 in infinity100.py at spatial radius .024. The analytic remainder used there, \(10^{16}(4\cdot.024)^{420}/(1-4\cdot.024)\), covers each entry and the determinant. It applies by absolute summation to the algebra-valued input. For the second, the first row of the adjugate difference has exactly vanishing coefficients in degrees zero and one. Use the bounds for the absolute sums of order two and the second row on .20 proved in Infinity100. No assertion of exact zero is inferred from an interval.

For the perturbations use a ball represented by a scalar center \(c\) and a remainder of algebra norm at most \(e\). Products use the two linear contributions and the product of the remainders. Inversion at \(|c|>e\) costs \(e/(|c|(|c|-e))\) beyond the scalar inverse. The exponential costs \(e^c(\exp(e)-1)\) beyond its scalar value because \(c\) is real. These bounds remain valid with outward scalar enclosures. Differentiate the formulas in a second slot using the product and chain rules, including \(\chi=\tanh\alpha\) and \(e^{-4\alpha}\). This evaluates six partial derivatives without treating a complex jet as an ordered real interval. The columns below are row-sum upper bounds in these norms.

| Independent variable | \(Q\) | \(V\) |
|---|---:|---:|
|rate within .00031 of the critical value|20.9|1.9|
|current width excess|12.2|0|
|current center|10.3|0|
|delayed width excess|0|2.2|
|delayed center|0|2.4|
|shifted spatial argument in the frame|0|1.4|

The state components range over balls of radius .054 and the two frame inputs have norm at most .024. The current input to the frame is fixed in this comparison. In local118.py the symbols \(v=\chi\pm2-T\) represent the coefficients of the removable quotient. Thus the first-row width derivatives in the normalized blocks are \(v+4\) and \(4-v\), respectively. For either block the tilted frame is multiplied on the right of the Jacobian.

Using the table on the straight segments to the critical polynomial at its two arguments, and including .001 per site divided by \(j\) as a reserve for the small solution tubes, gives
\[
 \|Q-Q_c\|\le28a+.04/j,\qquad \|V-V_c\|\le3a+.01/j.
\]
For example the current rate coefficient is bounded by \(20.9(1.24)+22.5(.052)<28\). For the delayed one use \(1.9(1.24)+4.6(.052)+1.4(.013)<3\). Consequently \(\|Q^{-1}\|<2\) and
\[
 \|Q^{-1}V\|\le
 \frac{1+5(1.187)^2/j+1.1(3a+.01/j)}{1-1.1(28a+.04/j)}
 <1+33/j .
\]
This uses \(ja<.6\). The rational frame bounds in Radius118.lean give a separate comparison for smaller radii. The .6 calculation here uses the displayed inequality directly.

## 4. Transport, identification and the final projection

For the frame error use \(W_j=10^9 j b_j\). The delayed error at the next radius costs at most \((1+1/j)^{229} W_{j+1}\) at the current radius. Since \(W_j\) is proportional to \(j^{-320}\),
\[
 (1+33/j)(1+1/j)^{229}W_{j+1}\le (1-10/j)W_j .
\]
The stronger coefficient 66 in [Radius118.lean](../lean/Radius118.lean) is also valid in this last inequality. The normalized force from the residual, even multiplied by three, uses at most \(.0006 W_j/j\). Both physical displacements fit the reserved bounds by \(W_J<2\cdot10^{-116}\) and subsequent decay. The frame has norm below three by Infinity100. Its inverse costs below four by the determinant of \(P_0\), the adjugate bound and a Neumann perturbation by \(sP_1\).

Start a finite orbit at any later site with zero frame error. At a step interpolate the delayed perturbation and residual force from zero. The inverse and transfer estimates apply throughout this segment as long as the state stays in the tube. Integration gives the preceding strict upper bound, excluding a first exit. The inverse remains bounded and the path has a limit at a putative finite endpoint, hence the implicit equation continues there. This constructs the unique local branch, holomorphically in the delayed input and position. Two continuations in the tube agree by the small Jacobian variation, or by the frozen inverse argument of InfinityCheck114. Dependence on a more distant terminal seed tends to zero at each fixed site, since \(W_m(m/j)^{229+33}\to0\). The estimates hold on the complex position ball, giving locally uniform convergence.

The identification with the selected physical jets is the dyadic argument in Parts 3–5 of InfinityCheck114 with \(p=320\) and \(K=229\). The fixed chart is analytic in a neighborhood of zero by the independent determinant and pole estimates. The far real-sector argument requires \(p>6\). The comparison at a fixed late site gives a difference \(O(m^{-p+8})\) on a disk of size \(c/m\), so every extracted coefficient through 229 converges since \(320-8-229>0\). This comparison can use a smaller constant \(c\) than the one here. At each fixed finite cutoff the polynomial jets are the same, determined by the scalar branch and nonsingular triangular equations. Transport back by the selected local inverses identifies the limiting jet on the current radii. Nothing here supplies a fixed analytic mesh neighborhood for the whole infinite series.

At \(J\), discard spatial terms 270 through 641 at the **same** argument, now unshifted. The error in physical coordinates is at most
\[
 \frac{.207}{1-r/.007}
 \left(\frac{1.187}{.040\sqrt J}\right)^{270}
 < 2.19\cdot10^{-61}.
\]
Adding \(W_J\) and allowing a factor four on the discarded terms proves the claim. In particular this improves the weaker input needed in [FiniteOther118](FiniteOther118.md) and gives the input for [FiniteWide118](FiniteWide118.md).
