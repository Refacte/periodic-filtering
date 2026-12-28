# Theorems 231–235 and the excursion test

[Radius](../paper/Optimal124.tex) · [Rise and joint costs](../paper/Tilt124.tex) · [Excursion](Rise124.md) · [Independent checks](../computations/radius125.py) · [Output](../computations/radius125.log)

The five statements and the supplement survive this review under their indicated hypotheses. For 232 intersect the two sets of observations. The new interval for the odd anchor used in the previous calculation is actually wider than the old one. The even anchor improves substantially. Using both gives
\[
                 289.886848<R_*<289.887113.
\]
Sections 4–6 below give additional conditional sign tests. They do not assert the required physical continuation to radius 1.10, the outer estimates, or a bound on the continued jump.

The independent checker imports no paper code. It uses Arb at 135 decimal digits, the endpoint intervals from [endpoint111](../computations/endpoint111.log), the first eleven model terms of [diag114](../computations/diag114-34.txt) with the certified error of [Section 560](../paper/FurtherReviewed116.tex), and the observations in [allorders122](../computations/allorders122.log) and [price124](../computations/price124.log). Run python -B radius125.py with assertions enabled. Decimal interval readings and numerical proposals are kept separate from tests of strict inequalities. The new tests verify sufficient numerical constants. They do not regenerate the original stationary observations.

## 1. Lines of Optimal124.tex

**4–26.** In the weighted cost the coordinate of weight zero at 245 is still part of the odd walk. The square summable increments define a larger Hilbert space than the class with \(d_m=O(m^{-11})\). Sufficiency on the larger space transfers, but necessity in the smaller class requires checking the optimizer there. Failure here means \(\|Lu+c\|\ge\tau\), including equality. An open input ball is essential for the exact radius.

**29–36.** Each parity has \(w_{ji}=O(i^{8.42-22})\). The sum of squared matrix entries is \(\sum i\,w_{ji}\). For \(y\in\ell^2\),
\[
 \|L^*y\|_1\le \sum_{j,i} i\sqrt{w_{ji}}\, |y_{ji}|
 \le \Big(\sum_{j,i} i^2w_{ji}\Big)^{1/2}\|y\|_2.
\]
The coordinates of \(b_0\) are positive tail sums of weights times the positive anchors, including the first odd entry. The operator \(H\) preserves nonnegativity. The first term of the Neumann series already decreases strictly in every coordinate. The normal equation implies \(\ell^1\) summability of the optimizer, hence bounded states and the required decay on both parities. There is no such inference for arbitrary square summable increments.

**41–47.** The weight mass bound gives \(\|c\|^2<2\cdot .001\cdot94^2<\tau^2\). Compactness and self-adjoint positivity give a top eigenvector, with positive eigenvalue by the 18-increment test. Replacing the eigenvector by its absolute values preserves its norm and can only raise the Rayleigh quotient. Maximality therefore gives a nonnegative top eigenvector \(e\), even in a multiple eigenspace. Its pairing with \(b_0\) is positive. Then \(\langle v_\lambda,e\rangle=\langle b_0,e\rangle/(\lambda-\|H\|)\). In particular \(\|Lv_\lambda\|\ge\sqrt{\|H\|}\,|\langle v_\lambda,e\rangle|\). The cost is strictly decreasing because all positive-weight components of \(Lv_\lambda+c\) are positive and strictly decreasing. Resolvent continuity suffices for attainment.

**49–63.** Expanding the quadratic form gives exactly the stated square identity since \((\lambda I-H)v=b_0\). The gap is at least \((\lambda-\|H\|)\|u-v\|^2\), which forces uniqueness when the failure radius is attained. Evaluating every other bound on that same input yields the maximum formula, including its direction. Each mass is below .001 including the omitted tail. The finite test vector on the even parity gives \(\|H_N\|>.004\), hence the same strict lower bound for \(\|H\|\). Cauchy–Schwarz on the first odd column gives \(0<v_{243,1}<192\). Thus \(0<Z_{245}<286\). Substituting \(X_{247}=(Z_{245}+A_{245})\,245\cdot244/(\phi_{245}\,227\cdot226)\), \(A_m=\phi_m C_m\), gives \(28<X_{247}<33\), inside the **original** observation. This argument does not impose more recent, tighter constraints at 245.

**65–75.** The recurrence is used for positive \(\lambda\). A positive solution including \(P_0\) gives \(v_i=z_j q_i/(\lambda P_0)\) with \(q_i=\sum_{k\ge i}w_{jk}P_k\). Then \(\lambda v=H_Nv+b_{0,N}\), and the top eigenvector pairing proves \(\lambda>\|H_N\|\). The scalar term is \(\langle c_N,L_Nv+c_N\rangle=\sum z_j^2 q_{j1}/P_{j0}\). The independent implementation instead propagates the unloaded squared-state coefficients \(g\) backwards via \(g\gets \lambda(w+g)/(\lambda-w-g)\). It verifies every denominator, propagates the equality increments forwards, evaluates their energy and output cost separately, and checks consistency with the square identity.

**80–106.** For \(M=4095,4096\) the tail majorant has exponent 13 by the weight formula. The mass and first moment bounds follow as in [Section 685](../paper/Energy123.tex) with \(k=1\) the first omitted term. Summing the state inequality on each chain uses \(\|u_{243}\|^2+\|u_{244}\|^2\le290^2\), avoiding an extra factor two. The new calculation gives \(\Delta<7.383\cdot10^{-11}\). Upper and lower corner tests both pass. Extending a finite failure by zero increments gives an infinite failure, so \(R_*\le R_N\). The lower-corner witness gives \(R_*<290\), allowing the truncation estimate on the infinite optimizer. For the finite optimal multiplier the truncated infinite optimizer has retained cost at most \(\tau^2-\lambda_N(R_N^2-R_*^2)\) and at least \(\tau^2-\Delta\). Use \(\lambda_N>.004\), \(R_N+R_*>579\). These bounds are uniform over the actual original anchor boxes.

**108–115.** The proxy uses \(\lambda=.006109\), not the optimizing multiplier. The component of slack is \((1-(r+3\cdot10^{-6})/\|v\|)^2\langle b_{0,N},v\rangle\), with \(\langle b_{0,N},v\rangle<S_\lambda<76\). The verified norm ranges bound the relative discrepancy by \(.101/289\). The new calculation also reproduces both floors of \(10^{16}g_j\). The old odd box \((92.97320,92.97373)\) is contained in the coarser odd box printed in price124. Use the original reading at 243 and the new reading at 244, enclosing the latter by \((92.4191295144,92.4197702653)\). The original proxy argument is valid throughout the intersection. Direct recomputation gives the narrower bracket stated at the top. No narrower constraint on \(X_{247}\) was added to the comparison problem.

## 2. Lines of Tilt124.tex

**4–28.** Set \(a=\rho-1\), \(P_j^a=P_j|_{(0,a)}/p_j\). All indices used are above 11. The probability law has normalizer \(\beta_j=10!/(j)_{11}\). The independent computation integrates powers after \(x=1/(1+u)\). For \(0\le d<j-10\) and \(R>1\),
\[
 I_{j,d}(R)=\int_0^{R-1}u^d\,dP_j
 =\beta_j^{-1}\sum_{k=0}^{10+d}(-1)^k\binom{10+d}{k}
       \frac{1-R^{-(j-10-d+k)}}{j-10-d+k}.
\]
It gives \(p_j=I_{j,0}(\rho)\) and \(\mu_j=I_{j,1}(\rho)/p_j\). The formula in the paper is equivalent by differentiation at variable \(a\) and the initial value zero for both integrals. The likelihood ratio decreases strictly. This gives strict ordering of means and increasing left masses. No jump is assumed beyond \(a\).

**30–39.** The conditions at both outer joins in [Section 566](../paper/FurtherReviewed116.tex) are important. The local logarithmic representations and the bank and join assumptions make the conditional integrals finite. There is a common jump on each parity. Taking real parts and projecting off the polynomial through 226 leaves a single Bessel budget for all these modes. No factor of \(\rho^{-j}\) belongs inside the probability law. The conversion from the jump integral to \(Z_j\) uses \(\phi_j\beta_j/b=10!/(bF)\).

**44–74.** The covariance sign follows by the two-copy product since both functions are nonincreasing. After comparing normalized expectations one must multiply by \(p_m\), yielding \(r=p_m/p_{m-2}\ge1\). Subtracting the previous state adds \((r-1)Z_{m-2}\). The lower estimate \(-407k\) follows from the separate positive starts and \(k=\lfloor(m-245)/2\rfloor\) prior steps of the same parity. Cauchy–Schwarz uses just the two modes. The independent maxima are all attained at 245, strictly below 386, 391 and 401.

**76–85.** The ratio of successive terms in \(mT_{m-2}(10)\) is bounded by \((m+1)(m-1)/(m(m-11)\rho)\), below one from 600. The corresponding plain tails decrease, and \(\eta_{j+1}/\eta_j=(j+1)/((j-10)\rho)<1\) here. Bound the earlier mean by \(11/(m-13)\). The later mean falls below its full mean by at most \(11T_m(11)/((m-11)p_m)\). This gives the displayed estimate and cost below 101, including the initial-state and angular terms.

**94–130.** For active \(i\), subtract \(y_i^2+2y_i(t-s)\) from \(x_i^2\). The result is \((x_i-y_i)^2+2y_i(x_i+s-g_i)\ge0\). For inactive \(i\) it is just \(x_i^2\). The balancing equation leaves the extra \(w(s-t)^2\) on summation. The zero root and the empty active set are valid, including an empty \(I\). If \(B<0\) both sides fail. In the dual inequality take \(E\ge0\) as a norm budget, as in Section 696. Equality for positive minimum follows with \(a_i=c_i y_i\).

**135–169.** A failed sign at \(m\) forces the displayed inequalities with **negative** target outer error in the common variable \(s\). Its square is counted once. The independent calculation uses nine earlier indices and lower endpoints of the margins with \(4503063779<b\) in all error coefficients. Sort the lower margins in descending order and maximize the weighted sum divided by \(w\) plus the total active weight over the prefixes, including the empty prefix. The checker tests the proposed balance by interval overlap and strict active/inactive separation. The proof uses the final weighted dual inequality with the proposed nonnegative dyadic weights. It needs no assertion of exact balance from interval overlap. The minimum costs exceed 1.417, 1.234, 1.118 and .808 in the displayed units. The unique minimizing indices for the checked lower estimates are 245, 245, 245 and 265.

**171–180.** The right side needs the two inverse masses. Since each is below \(1/.99\), the Euclidean norm of the two coefficients is at most \(\sqrt2\,\eta_{243}/.99<2\eta_{243}\). This justifies even the looser bound written there. The positive anchors and increasing \(\phi_m\), together with \(C_m>.99\), complete the tail. The sign result starts at \(n=m+2=247\), so the earlier sign theorem supplies the rest.

## 3. Lines of Rise124.md

**9–16.** Substitution gives \(Z_{247}>90,\ Z_{248}>-153\), with no assumption of positivity of the second anchor. The tests of \(A_m+z_i\) against \(453k\) and \(1630\sqrt k\) pass at every listed index. From 600 the full-power lower bound applies since the geometric debit is below .01 and decreases by the factorial ratio. For the finite version of the energy test use Theorem 236 for the remaining signs. There is no step allowing deletion of the untested tail from the infinite norm itself.

**20–39.** Subtracting a polynomial of degree 246 leaves all modes from 247, including both anchors. With the conditional likelihood ratio the crossing is inside \((0,.10)\) since the ratio decreases strictly and integrates to one under the earlier probability. The negative and positive parts have equal mass. Their ordered product is absolutely continuous, so a two-variable almost everywhere assumption suffices. The step maximizing the difference at a single pair need not maximize it at other pairs or be realizable as a physical jump.

**43–68.** The factor \(p_m\) and the term \((153+407k)(r-1)\) are both needed for the adjacent-step estimate. For the direct test divide by the two masses separately and count both angular errors in one two-dimensional norm. Direct power integration at the crossing reproduces the three strict maxima at 249 and the five strict minima at 280, 277, 271, 263 and 250. The third minimum exceeds 5.6977. These are extrema of the numerical comparison bounds only.

**72–80.** For \(i=m-2\), the unconditioned likelihood ratio is \(C(m)(1+u)^{-2}\). Its first moment is one and second moment \(C(m)/C(m+2)\). Restriction to the interval and replacing the earlier density by \(r\) times itself can only reduce the integral of the positive part. This proves the bound on \(p_mD_{mi}\). Dropping \(p_m\) on the left without compensation would be unjustified. The two remaining large-index comparisons use \(p_{247}>.998\) and the bounds on the two angular errors. Both pass.

## 4. A sign test using a single conditional negative-jump moment

Assume the regular continuation and connector conditions of [Section 566](../paper/FurtherReviewed116.tex) to \(\rho=1+a\ge250/239\), and signs through order 250 as in [Theorem 230](../paper/Decimal124.tex). Use the real part of the normalized oriented jump sum \(q\) on the parity of interest. Let \(h_m\) be the real part of the angular Fourier coefficient of \(D_*\) on the circle, before division by \(b\). In this section only \(m\ge249\) is needed. Define \(S_0=10!/(bF)\), \(F=2(246)_{10}\), \(\eta_m=\phi_m\rho^{-m}/b\), and \(A_m=\phi_m C_m\).

**Criterion.** Suppose
\[
 h_m\ge -10^{21}(\rho/1.10)^{249}\quad(m\ge249),\qquad
 q(u)\ge-W(u)\quad(0<u<a)
\]
on each parity, where \(W\) is nonnegative, nondecreasing and
\[
                       \mathbb E_{249} W\le2.737\cdot10^{30}.
\]
The expectation throughout uses the conditional law on \((0,a)\). These conditions suffice for onset at 230.

**Proof.** The signed quantity after multiplication by \(\phi_m\) is
\[
 A_m+\eta_m h_m+S_0 p_m\mathbb E_m q.
\]
Here \(A_{249}>3117,\ A_{250}>3117\), and \(A_m\) increases on each parity by positivity of the factorial corrections and decrease of the scaled geometric debit, as in Section 567. The ratio of consecutive \(\eta\)'s is at most one. The outer error thus costs less than 1481.515. The negative cut contribution costs at most \(S_0\mathbb E_{249}W\) by \(p_m\le1\) and stochastic ordering. The sum of the two error bounds is strictly below 3117. Rounding 1481.515 up to 1482 in this particular comparison would miss the target. Following [Section 669](../paper/Project122.tex), an outer norm after subtracting any polynomial of degree at most 248 suffices for the angular hypothesis. A common lower bound on the individual high Fourier coefficients is enough.

For \(a=.10\) set \(t=u/a\), \(M_{m,d}=\mathbb E_m t^d=I_{m,d}(\rho)/(p_m a^d)\). The following choices \(W=Bt^d\) all work.

| \(d\) | \(M_{249,d}\) approximately | Sufficient \(B\) |
|---:|---:|---:|
| 0 | 1 | \(2.73\cdot10^{30}\) |
| 4 | .07459516902 | \(3.66\cdot10^{31}\) |
| 10 | .00938216803 | \(2.91\cdot10^{32}\) |
| 23 | .00177985129 | \(1.53\cdot10^{33}\) |

## 5. How a few positive coefficients affect the test

The local coefficient of \(u^{j-11}\) in the normalized jump is \(A^j h^*_{n,j}/(\pi(j-1)!)\) for \(j\ge11\), with the parity of \(n=m+2\). Indeed the derivative of the logarithmic factor of order \(j\) contributes \(j\) times its Taylor coefficient with the cut orientation and sign of Sections 539–540. Integration against \(u^{j-1}(1+u)^{-m-1}\) gives \((j-1)!/(m)_j\), recovering the exact numerator in Section 560. The geometric correction is entire. The first \(d\) normalized coefficients consequently need physical information through order \(10+d\). A radius covering the cut is a separate hypothesis from the local coefficient calculation.

**Disk lemma.** Let \(f\) be holomorphic on the unit disk, \(|f|\le1\). Suppose its first \(d\) Taylor coefficients, starting from order zero, have nonnegative real parts. For \(0<t<1\),
\[
                         \Re f(t)\ge-t^d.
\]
The example \(-z^d\) attains the bound. To prove it, symmetrize using \((f(z)+\overline{f(\bar z)})/2\). For real coefficients set \(c=f(0)\) and assume \(d>0\). If \(c=1\) the function is constant. Otherwise \(0\le c<1\) and
\[
 g(z)=\frac{f(z)-c}{z(1-c f(z))}
\]
maps into the closed disk by Schwarz's lemma. In the Taylor expansion the first \(d-1\) coefficients of \(g\) are nonnegative, by expanding \((1-c^2-c(f-c))^{-1}\). Then \(f(t)=(c+t g(t))/(1+ctg(t))\ge t g(t)\). Induction starting with \(d=0\) proves the claim. Apply the lemma to the analytic normalized jump on the cut disk divided by \(B\) to use any of the rows of Section 4.

**Only a lower real-part bound.** If instead \(\Re f\ge-1\), with the same coefficient conditions and \(d\ge1\), then
\[
                 \Re f(t)\ge-\frac{2t^d}{1+t^d}.
\]
On a circle of radius \(R>t\) put \(v=t/R\) and use the Poisson integral of \(1+\Re f\). A lower bound for the Poisson kernel \(P_v\) is
\[
 P_v(\theta)\left(1-\frac{2v^d}{(1+v^d)^2}(1+\cos d\theta)\right).
\]
Its Fourier coefficient of index \(k\) for \(0\le k<d\) is \(v^k(1-v^{2(d-k)})/(1+v^d)^2\), and the higher coefficients vanish. Integration against \(1+\Re f\ge0\) gives at least the constant coefficient \((1-v^d)/(1+v^d)\). Let \(R\) increase to one. Equality is possible with \(-2z^d/(1+z^d)\). At \(d=4\) the envelope has mean at most \(2(M_{249,4}-M_{249,8}+M_{249,12})<.130012\) times its scale, using \(t^4/(1+t^4)\le t^4-t^8+t^{12}\). Thus a lower bound \(-2.10\cdot10^{31}\) on the real part of the continued jump in \(|u|<.10\) suffices with the same outer hypothesis.

**One norm for two continuations and the outer arc.** Let \(a=.10\), \(0<r\le a\). Suppose that after subtracting the same polynomial of degree at most 248 the modulus of \(D_*\) is at most \(E\)

* on the outer arcs of radius 1.10,
* on both continuations along each circle \(|z\mp1|=r\), and
* on the two banks from distance \(r\) through \(a\) at each end.

Require holomorphic continuation of the normalized jump sums to \(|u|<r\) with boundary values matching the differences of these two continuations and continuity up to that circle. On the jump circle, the two differences each cost at most \(2E\), so \(|q|\le2E/(\pi r^{10})\) by maximum modulus. For the outer piece of each cut the same estimate follows from \(u\ge r\). With the first \(d\) coefficients nonnegative as above, the disk lemma yields the increasing envelope \(W(u)=2E(u/r)^d/(\pi r^{10})\) throughout the interval. Therefore a sufficient inequality is
\[
 1482\,E/10^{21}
 +S_0 M_{249,d}\, (.10/r)^d\frac{2E}{\pi r^{10}}<3117 .
\]
Verified sufficient rows are

| \(d\) | \(r\) | \(E\) |
|---:|---:|---:|
| 0 | .10 | \(5.89\cdot10^{20}\) |
| 4 | .10 | \(1.76\cdot10^{21}\) |
| 4 | .09 | \(1.14\cdot10^{21}\) |
| 23 | .10 | \(2.09\cdot10^{21}\) |

The first row requires no positive Taylor data after subtraction. A bound only on the exterior arc cannot be substituted for control of the other continuation.

## 6. A stronger upper test by comparing ordered harmonic functions

This test targets a different inequality. It places an **upper** bound on the real part of the remainder after the cubic term and exploits the two late readings. It needs no lower bound on that remainder.

Assume the hypotheses of Theorem 230 and regular continuation as in Section 566 at \(\rho=1.10\). Write \(t=10u\) and let \(\nu_m\) be the conditional law of \(t\) on \((0,1)\), with expectations \(\mathbb E_m\) and moments \(M_{m,j}=\mathbb E_m t^j\). Use the real normalized jump for each parity separately. Assume
\[
 q(.10 t)=c_0+c_1t+c_2t^2+c_3t^3+t^4 f(t),\qquad
 c_1,c_2,c_3\le10^{29}.
\]
The constant \(c_0\) is unrestricted. Require \(f\) real, integrable under the conditional laws, and
\[
     h(t)=(B-f(t))\frac{1+t}{1-t}
     \quad\text{nonnegative and nondecreasing on }(0,1).
\]
This holds when \(f\) is the trace of a real harmonic function on the unit disk bounded above by \(B\). Indeed by the Poisson formula for \(B-f\) in a disk of radius \(R\), for \(0<s<t<R\) the ratio of kernels at \(t\) and \(s\) is smallest at angle \(\pi\). Hence
\[
 B-f(t)\ \ge\ \frac{(R-t)(R+s)}{(R+t)(R-s)}(B-f(s)).
\]
Let \(R\) increase to one. A different sufficient condition uses just the real interval, namely \(f(0)\le B\) and \(f+(1-t^2)f'/2\le B\) for a locally absolutely continuous function up to each \(t<1\), by differentiating \(h\).

### Why only two initial comparisons are needed

Put \(g(t)=t^4(1-t)/(1+t)\). This function increases and then decreases strictly between its zero endpoints, as follows from \(4/t-2/(1-t^2)\). For the two initial pairs \(i=247,248,\ m=i+2\) one has
\[
                    \mathbb E_i g>\mathbb E_m g .
\]
For a direct check write \(\Delta_j=M_{i,j}-M_{m,j}\) and \(N_4=\int t^4(d\nu_m-d\nu_i)_+\). The crossing gives \(N_4\) by integrating up to the crossing only. Since
\[
 g(t)=\tfrac12 t^4(1-t)+\tfrac12t^4(1-t)^2/(1+t),
\]
the difference of expectations is at least \((\Delta_4-\Delta_5-N_4)/2\). Both checks give more than .00021.

The inequality propagates to every later pair. Suppose \(v_i=\mathbb E_i g>v_{i+2}\). In the law \(\nu_{i+2}\) let \(G=g-v_{i+2}\) and \(x=(1+.10t)^{-2}\). Then \(\mathbb E_{i+2}G=0\) and \(\mathbb E_{i+2}(G/x)>0\) by tilting back to \(\nu_i\). The function \(G\) has two roots, is positive between them and negative outside them. The secant \(a+b x\) of \(1/x\) at the corresponding two \(x\)-values has \(b<0\). By convexity \(G/x\le G(a+b x)\) everywhere. Taking expectations gives \(\mathbb E_{i+2}(G x)<0\). This is exactly \(v_{i+4}<v_{i+2}\) after normalization. Induct separately on each parity.

For any \(m>i\ge247\) of matching parity the measure \(d\nu_i-d\nu_m\) is negative before its crossing and positive after it. The measure \(g(d\nu_i-d\nu_m)\) has the same ordering and positive total mass. Multiplication by the nonnegative nondecreasing function \(h\) therefore gives nonnegative integral, by comparison with its value at the crossing. Even if \(h\) is unbounded near one, \(gh=t^4(B-f)\) is integrable. We conclude
\[
 \mathbb E_i[t^4 f]-\mathbb E_m[t^4 f]\le B\Delta_4,\qquad
 \mathbb E_i q-\mathbb E_m q\le 10^{29}\sum_{j=1}^3\Delta_j+B\Delta_4=:H_{im}.
\]
Equality in the first comparison is possible with \(f=B\). Writing the bound on the whole jump directly in terms of its absolute value would lose this cancellation.

### Consequences for the physical tests

Let \(E_{246}\) have the meaning in Rise124. Each row is sufficient on the stated analytic and observation hypotheses.

| Conclusion | \(E_{246}/10^{21}\) | \(B/10^{32}\) |
|---|---:|---:|
| Onset at 230 | 0 | 4.09 |
| Same | .50 | 3.54 |
| Same | 1 | 2.88 |
| Same | 1.25 | 2.42 |
| Same | 1.40 | .80 |
| \(u_m\ge-407\) for every \(m\ge245\) | 0 | 2.85 |
| Same | .10 | 1.30 |
| Same | .15 | .52 |

For the first five rows use \(i=247\) or 248 of the same parity with \(z_{247}=90,\ z_{248}=-153\). As in Rise124 the required strict inequality is
\[
 z_i/p_i+A_m/p_m>
 E_{246}\sqrt{(\eta_i/p_i)^2+(\eta_m/p_m)^2}+S_0 H_{im}.
\]
For the final three rows apply Theorem 230 through 248. Use \(i=m-2,\ r=p_m/p_i,\ k=\lfloor(m-249)/2\rfloor\). Induction with the same two starting bounds gives
\[
 -u_m\le(153+407k)(r-1)
       +E_{246}\sqrt{\eta_m^2+r^2\eta_i^2}+S_0 p_m H_{im}.
\]
The independent program solves each inequality for the largest allowed \(B\) through 599. It checks strict separation of each limiting index. For the signs at \(E_{246}=10^{21}\), the minimum occurs at \(m=265\) and exceeds \(2.8855\cdot10^{32}\). For the steps at \(10^{20}\), the minimum occurs at 249 and exceeds \(1.3048\cdot10^{32}\).

From 600 on the first five rows use
\[
 .99\phi_{600}-154>1.4\cdot1700+
                   S_0(4.09\cdot10^{32}+3\cdot10^{29}).
\]
For the last three rows the first two terms together are below one by Section 3 above. The conditional moments decrease, so \(\Delta_4<M_{598,4}<.00205\) and \(\sum_{j=1}^3\Delta_j<.235\). The remaining contribution plus one costs less than 407. This completes both conditional implications.

The assumption on \(h\) can be checked without a complex disk, though it is not established here for the physical jumps. Local Taylor data alone imply none of the needed bounds on the whole interval.
