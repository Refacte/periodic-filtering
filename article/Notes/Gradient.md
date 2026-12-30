# What every minimax rule does near zero

For a normalized finite exponential bank the optimal unrestricted linear tap filter is unique. More strongly, every unrestricted minimax rule, even if nonlinear, has this filter as its Fréchet derivative at zero on bounded observations with the supremum norm. The first-order approximation is uniform over the entire class of minimax rules. These results and their consequences below are written arguments. They use the half-line notation of Section 3.

## Uniqueness of the minimizing heights

Fix \(D\ge0\). Take finite minimizers and their paired samples on the first \(N\) cells. Extend the arrays by zeros. The trial with zero heights bounds the costs by \(Z_0\), hence (3) bounds the height norms in \(\ell^1\). Choose a coordinatewise convergent subsequence of both arrays. Each fixed cell and tap eventually uses the full local data. Fatou gives a summable limiting height array \(x\) with \(J_D(x)\le V(D)\) by exhaustion, so it minimizes by (4).

Denote the limiting samples by \(z\). The finite contact and balance statements give all of the following properties in the limit.
* \(z_0=z_1=0\), all samples belong to \([-D,0]\), and a strictly negative sample is isolated. At such a sample the height is nonpositive.
* At any positive height the sample is zero. The tap and sample satisfy complementary slackness.
* The sign balance \(B_{j-1}+A_j=z_{j-1}+z_{j+1}-2z_j\) holds at every \(j\ge1\). Indeed each cell kernel converges uniformly. The limiting kernel is strictly convex on the cell, hence has at most two zeros there. Dominated convergence gives convergence of the sign integrals.

If \(z_j<0\), the right side of the balance is strictly positive. Were either neighboring height nonpositive, the shared cell would be strictly negative inside and contribute \(-1/2\), making a positive sum impossible. Thus both neighboring heights are strictly positive even in the limit.

Every cell has both signs in its interior. A nonnegative cell has a positive endpoint, necessarily an interior knot of the half-line. At this zero sample the sign sum is nonpositive. But one contribution is \(1/2\) and the other is strictly greater than \(-1/2\) by continuity, a contradiction. For a nonpositive cell take its right endpoint \(j\). Since \(x_j\le0\), both neighboring samples are zero by the previous paragraph. Balance would require the next contribution to be at least \(1/2\), forcing a nonnegative cell.

For any other minimizer, convexity and equality at the midpoint imply that on each cell the two kernels cannot have strictly opposite signs at any interior point. Indeed continuity would give a strict integral improvement there, and no other term can offset it. Hence they share every sign-changing root of the first kernel. Their difference is affine on each cell, vanishes at zero, and vanishes at one interior point of each cell. Induction gives equality everywhere. Denote the unique minimizing heights by \(x(D)\) and the corresponding taps by \(\beta(D)\).

## Strong convergence and the price derivative

For fixed \(D\), even arrays of finite heights with costs tending to \(V(D)\) as \(N\to\infty\) converge to \(x(D)\) in \(\ell^1\). The same holds for minimizing sequences of infinite arrays. In either case every subsequence has a further coordinatewise convergent subsequence with this limit, as above. For fixed \(m\), the cost of the cells and taps with indices below \(m\) converges. The remaining cost therefore tends to the corresponding tail cost of the minimizer. By (3) the height norm from \(m\) onward is at most four times the remaining cost plus \(4Z_m\), also on finite records since \(x_N=0\). This proves strong convergence. The tap arrays converge in the same norm. Their second-difference map has norm at most four, and the omitted hat mass in the finite problem is exactly the mass past \(N\), counting the missing half hat at \(N\).

For \(d\to D\) within the nonnegative axis, \(J_d(x(d))\le Z_0\), giving uniformly bounded tap norms. Testing at \(x(D)\) and replacing \(d\) by \(D\) at \(x(d)\) therefore gives \(J_D(x(d))\to V(D)\). Thus the taps depend continuously on \(D\) in \(\ell^1\). Comparing costs in both directions now gives
\[
 P(\beta(d))\le \frac{V(d)-V(D)}{d-D}\le P(\beta(D))\qquad(d>D).
\]
In particular \(V\) is continuously differentiable, with the right derivative at zero, and \(V'(D)=P(\beta(D))\).

This is an exact sign criterion. The following are equivalent for a given bank and width.
* A nonnegative linear rule attains unrestricted minimax error.
* \(V'(D)=0\).
* \(V(D)=V(1/16)\).

Indeed \(V\) is nondecreasing and concave by (4), and constant from \(1/16\) onward. The derivative formula and the linear attainment in Section 3 give sufficiency. Necessity also follows directly from the order price there. Even the smallest allowable downward response \(L\) in (1) that still achieves unrestricted error is \(V'(D)\), by (2) and concavity. In particular, the drop test of the exhaustion supplement gives nonnegative optimal taps at every width for a single pole and for banks failing its necessary rate or spread condition. Section 4 puts the least universal noise radius for nonnegative optimal taps in \((27/80000,28/80000]\), by \(D=2A\).

## The witness determines the precise cutoff

Let \(g_*\) be a maximizing signal for width \(1/16\) with the limiting samples above. Such a signal exists by taking a further subsequence of the finite witnesses, locally in \(C^1\). Sample bounds at zero and one and the derivative Lipschitz constraint give compactness on each fixed interval. Bounded interpolation and integrability pass the objective to the limit. For any maximizing signal, equality in the integration bound for \(x(1/16)\) forces its second derivative to be the kernel sign almost everywhere and forces tap complementarity. In fact the taps at 0 and 1 are positive. The first cell starts at zero, takes both signs and ends positive by strict convexity, so its initial slope is negative. The derivative at its right end is positive, whereas that of the next cell at its start must be negative since that cell has a negative point. Hence both samples are zero for every maximizing signal. The prescribed second derivative and these two samples give uniqueness on the half-line.

Consequently the least clipping width for this bank equals
\[
 D_p=\sup_{j\ge0}(-g_*(j)).
\]
The same witness works for every width at least \(D_p\). A smaller width has its own maximizing signal by the same compactness argument, and equality of values would contradict uniqueness at \(1/16\). So far this uses only a supremum of depths.

## A computable finite prefix for every possible negative tap

The supremum just obtained is a maximum for every fixed finite bank. Moreover the support of the negative taps for all noise levels together lies in a single finite prefix. The construction below may give a very conservative prefix.

Use the moment notation of the exhaustion supplement, writing \(m_j=\int_0^1 v p(j+v)\,dv\) to distinguish it from the full hat mass. Omit zero amplitudes. Then \(m_j=\sum_l c_l e^{-\lambda_l j}\), with \(c_l>0\). Let \(F_0=e^{\min_l\lambda_l}\). The ratios \(R_j=m_{j-1}/m_j\) decrease weakly to \(F_0\), by Cauchy-Schwarz and division by the slowest exponential. Find \(j_0\ge1\) with \(R_{j_0}<2F_0\). Define
\[
 C=\frac{8Z_0}{\min(m_{j_0-1},m_{j_0})},\qquad \sigma=0.000003 .
\]
An upper bound for \(Z_0\), for example \(\sum_{j\ge0}p(j)/8\) evaluated by geometric series, suffices. Choose an integer \(n_0\ge0\) with \(2F_0 C\sigma^{n_0}<.89\). All searches can use strict upper enclosures for computable data with known positive poles and amplitudes. If a comparison is inconclusive, test later indices at increasing precision.

Consider a depression at \(i=r+1\) on any finite untapered restriction, at any width. Suppose \(r\ge j_0+2n_0\). Use \(H=(1-a)^2\) from the moment proof. Its right propagation gives \(bF_0<2.3\), since every later ratio is at least \(F_0\). Therefore
\[
 2F_0 H < 4.6 b^3/1.95^2 < .033,\qquad H<.0025.
\]
The left propagation there can be stopped early. At a knot \(j\) in the chain let \(X_j=x_j/m_{j-1}\). The chain starts at \(r\) with \(x_j>0,\ B_{j-1}+1/2\le H\). For \(j\ge j_0+2\) it either gives \(X_j\le .51H\) immediately, or returns to the same hypotheses two knots earlier with
\[
 X_j\le .51H+1.02H^3(2F_0)^2X_{j-2}
 \le .51H+\sigma X_{j-2}.
\]
Indeed the terminal arc has length \(\delta\le H\) with \(\delta/(1-\delta)\le .51H\), and a negative intervening height has magnitude at most \(2\delta^2 x_{j-2}\). Only the two ratios in \(m_{j-3}/m_{j-1}\) enter, both at most \(2F_0\). The last coefficient is bounded by \(1.02\cdot .0025\cdot .033^2<\sigma\). These local steps do not require the global smallness assumption used for contradiction in the left propagation.

At \(j_0,j_0+1\) the height norm bound gives \(X_j\le C\) if the chain reaches that knot. Thus with \(n=\lfloor(r-j_0)/2\rfloor\), iteration gives \(X_r\le .52H+C\sigma^n\). But
\[
 .91<x_r/m_r=R_r X_r\le2F_0 X_r< .52\cdot .033+.89<.91 ,
\]
a contradiction. Hence \(z_i=0\) for all \(i> j_0+2n_0\), uniformly in record length and width. The same holds for the limiting witness. This proves the maximum assertion. For positive widths complementary slackness excludes negative taps there. Continuity of the taps extends the exclusion to zero width. This localizes possible negative coefficients without truncating the positive tail of the optimal filter. The scalar implications of the moment and contraction bounds are checked in RatioCut.lean.

## Perturbations of the entire observation sequence

Write \(Q(y)\) for the largest target \(I(f)\) consistent with the observation \(y\) at noise radius \(A\). Define \(Q_N\) on the first \(N\) cells, restricting the density without renormalizing, and let \(m_N=\int_0^N p\). For bounded \(y\) of norm \(\eta\le1/32\), the finite formula is
\[
 Q_N(y)=A m_N+\min_x\{J_D^N(x)+\langle\beta^N(x),y\rangle\}.
\]
Here the superscript denotes the finite costs and taps, padded with zeros. For each feasible signal its samples have the form \(y_j+A+z_j\) with \(-D\le z_j\le0\), giving the upper bound by integration by parts. For attainment, the expression inside braces is at least
\[
 (1/4-4\eta)\|x\|_1-Z_0-\eta
\]
by (3) and \(\|\beta^N(x)\|_1\le 1+4\|x\|_1\). Thus a minimizer exists. The finite separation argument in Section 1 adds just the fixed gradient of the linear term. Explicitly, writing each penalty as a maximum over \(z_j\), stationarity gives a simultaneous maximizing choice of these \(z_j\) with
\[
 B_{j-1}+A_j=(y+z)_{j-1}+(y+z)_{j+1}-2(y+z)_j .
\]
The derivative of the integral of the absolute kernel exists since zeros have measure zero. If the convex compact set of displayed gradient residuals excluded zero, strict separation would give a direction of negative directional derivative, contradicting minimality. Integrating the kernel sign twice with the specified samples gives matching derivatives by this equation and realizes the upper bound, including when \(A=0\).

For each fixed such \(y\), \(Q_N(y)\to Q(y)\). Restriction gives one direction. For the other take a subsequence attaining the upper limit and extract a locally \(C^1\) convergent subsequence as above. Throughout their records the signals are bounded in absolute value by \(\eta+A+1/8\). This gives convergence of the integrals and also proves that every history in this ball is possible.

Take any sequence of nonzero perturbations with \(\eta\to0\). For each choose \(N\to\infty\) so both \(Q_N(y)-Q(y)\) and \(Q_N(0)-Q(0)\) have magnitude at most \(\eta^2\). Let \(\beta_y^N,\beta_0^N\) be taps from minimizing the two finite objectives. The uniform coercive bound and the zero-height trial bound both tap norms independently of \(N\). Removing the linear term changes the cost at either minimizer by at most a constant times \(\eta\). Hence both are minimizing sequences for the unperturbed cost, and both tap arrays converge strongly to \(\beta(D)\). Testing each optimizer in the other problem gives
\[
 \langle\beta_y^N,y\rangle\le Q_N(y)-Q_N(0)\le\langle\beta_0^N,y\rangle .
\]
By the dual norm bound we obtain \(Q(y)=Q(0)+\langle\beta(D),y\rangle+o(\eta)\).

Finally \(Q(0)=A+V(D)\), and the smallest compatible target is \(-Q(-y)\) by symmetry. Every minimax rule satisfies
\[
 Q(y)-Q(0)\le R(y)\le Q(0)-Q(-y).
\]
Both bounds have the same first-order expansion, independent of the rule. This proves the derivative assertion and \(R(0)=0\). A linear rule on the natural data space must therefore agree on all bounded histories. In particular every minimizing tap filter has the specified coefficients. The derivative assertion concerns small bounded perturbations about the zero history. It does not presume global linearity or smoothness elsewhere.

## Linear rules on unbounded observations

In fact any minimizing linear rule on the natural data space agrees with the tap formula on every possible observation. Their difference vanishes on bounded histories by the derivative result. Fix a signal and its noise sequence, and for each integer \(N\) retain both from \(N\) onward. Before \(N\), prescribe the curvature \(\pm\operatorname{sgn}K\), matching the old value and derivative at \(N\) by integration backwards, and set the noise to \(\mp A\operatorname{sgn}\beta_j(D)\) for \(j<N\). The derivative still has Lipschitz constant at most one, including across the join. The change in observations has finite support, so the difference between the two rules is unchanged. Yet the target minus the tap estimate tends to either extreme of the optimal error interval, since \(|K|\) is integrable and the taps are summable. Both extremes must remain within this same interval after subtracting the difference between rules. Hence the difference is zero. Values on histories outside the model are immaterial.
