# The switch and the two ends of the record

Use the notation of Theorems 3 and 4 of the preceding supplement on uniform local recovery. A raw bank has density \(p(t)=\sum A_\nu e^{-\lambda_\nu t}\) with positive coefficients and rates. The cell moment \(m_j=\int_0^1 v p(j+v)\,dv\) gives \(q_j=m_{j+1}/m_j\). For the half-line plateau write \(x_j,d_j\) for height and depth, \(F_j=B_{j-1}+A_j\) for the sum of the incident sign integrals with linear hat weights, and
\[
 \beta_i=M_i+2x_i-x_{i-1}-x_{i+1},\qquad
 X_h=B_h+1/2+d_h .
\]
Here \(M_i\) is the full integral against the unit hat. Only positive even sites can carry depth. At such sites \(F_i=2d_i\). The goal is absolute accuracy on one depth, including across changes in the set of binding taps.

## Details of the logarithmic comparison

For fixed true terminal height in a pair let \(l,z\) be the odd and even heights. The input coefficient is \(\theta-1/2\). At increasing inputs the two minimum inequalities order the first heights in decreasing order. In the unconstrained problem equality would give the same pair by uniqueness, contradicting the first balance. The second gradient increases strictly when the first height is raised at a crossing and is nondecreasing in the second height. Thus the free \(z\) increases strictly. The free slack is continuous and strictly increasing. The constrained pair agrees with the free one when feasible and binds otherwise. At equality the two descriptions agree with zero multiplier.

On the binding portion \(z<0\), and \(z\) decreases weakly because \(2z=l+y-M_i\) for fixed terminal \(y\). Both cells move down pointwise. Thus the preceding missing length \(a\) increases and the terminal positive length \(e\) decreases. With inputs differing by \(\Delta>0\), the balances give
\[
 2\Delta=(e_1^2-e_2^2)+(a_2-a_1)(2+a_1+a_2),\qquad
 d_1-d_2=\Delta-(a_2^2-a_1^2).
\]
Since \(a_1+a_2\le2\), the depth difference belongs to \([0,\Delta]\). The outgoing value \(W=2e-e^2+d\) now decreases. From \(W_2\ge e_2,\ \theta_2\le e_2^4,\ e_2<.001\) we get
\[
 0\le\log(W_1/W_2)\le(1+2/e_2)\Delta/W_2
 \le 3\cdot10^{-6}\min(1,\log(\theta_2/\theta_1)).
\]
One must allow a reversal of direction. Split at the binding transition if present and then at the free zero of \(z\) if present. Add the logarithmic distances on these subintervals, using continuity at their endpoints. The log distances of the inputs add exactly.

There is a simpler argument on the positive free part. Use the preceding two root distances \(a,c\) with \(0<c<a,\ La<.8\). The preceding supplement gives \(z=H(a,c)\) from the chord through these roots. Its slope comparison \(0<H_a\le H_c\) holds throughout this convex region by the same secant bound \(L/(1-a)\), since \(L\ge\log 2400\). For two increasing inputs, with coordinates \((a,c),(b,f)\), apply the mean value theorem along their segment to get
\[
 0<z_2-z_1=U(b-a)+V(f-c),\qquad 0<U\le V.
\]
If \(b+f<a+c\), then \(b^2-f^2>a^2-c^2\) forces \(f<c\). The right side would be negative. Hence \(a+c\) is nondecreasing and \(\alpha_i/\theta=2/(a+c)-1\) is nonincreasing. The moment \(\alpha_i\) itself increases with \(z\). This proves the first log comparison by finite differences. The second comparison can be integrated in \(z\) on its full intervening interval by continuity and strict increase of the free \(z\). No differentiability of the optimizer at the switch is needed.

For an arbitrary terminal, the minimized strip value has derivative \(G-1/2\). The supporting inequality gives the lower bound. In the other direction perturb the terminal by \(v\) and the last even knot by \(v/2\). All retained slacks stay fixed and the directional coefficient is \(B_h+F_h/2\). Differentiation under the integral is valid since every cell has finitely many zeros. The two bounds prove the assertion. Along a segment from a joined minimum toward any other feasible suffix this derivative and convexity prove the suffix minimum inequality with the outgoing linear coefficient. This justifies the joining step even for a general convex suffix with a restricted domain.

## A positive join removes the length factor

**Theorem 5.** In Theorem 4 the left energy and choice of pair count can use \(72\) in place of \(72(T+9)\). With \(a\) absolute bits, put
\[
 \tau=2^{-a},\quad \Theta=\tau^3/4096,\quad
 J=500(3a+13),\quad m=5(3a+13).
\]
Take \(T\) least odd at least \(J+334+m\), and \(r\) least positive with
\[
 72\cdot4800^2(3/5)^r\le10^{-12}\Theta\tau.
\]
Then the same screen, deletion rule and solve need at most \(T+4+2r\) cells. At twenty bits \(r=221,\ T=37199\), giving 37645 cells.

**Proof.** Consider the suffix starting at odd \(b\) with true terminal \(x_n\) and artificial heights \(z\). The incoming moment is in \((0,1/4]\) by the stronger bounds of Theorem 3. In fact \(z_b>0\). Otherwise start at an odd \(j=b\) of nonpositive height with input \(0<w\le1/4\). Write \(R=p(j+1)/2,\ d=D_{j+1}\), using zero for a deleted constraint. Odd balance gives
\[
 e^2=1-w-d\in(0,1)
\]
because \(d\le1/2\) and the only positive arc is the terminal one. At its root the Green lower comparison gives
\(e z_j+(1-e)z_{j+1}\ge e(1-e)R\). Hence \(z_{j+1}\ge eR>0\).

A positive multiplier would force \(z_{j+2}=M_{j+1}+2z_{j+1}-z_j>M_{j+1}\). At the terminal this contradicts \(x_n\le2m_n\le M_{n-1}\). Otherwise the entire next cell is positive because its Green correction is at most \(tM_{j+1}\) at local coordinate \(t\). Then \(\gamma_{j+1}+d>1\), impossible at the next odd balance. Thus \(d=0,\ e\ge4/5\), and even balance gives \(\alpha_{j+1}=(1-e)^2\le1/20\). At its first root \(0<t\le1/20\), the Green upper comparison gives
\[
 t z_{j+2}\le(1-t)(tR-z_{j+1})<-tR.
\]
So the next odd height is below \(-R\) and the next input is \(t^2\in(0,1/4]\). Iterate until the terminal, contradicting \(x_n\ge-m_{n-1}\ge-p(n-1)/2\).

The retained tap at \(b+1\) and the original positive-height argument now give \(0<z_b\le2m_b\). Also \(0<x_b\le2m_b\). With \(P=p(k+1)\), the two admissible joins \(h=b-1\) give
\[
 q_h m_b\le m_{b+1}\le4800^2m_k,\qquad
 \tau m_k\le12m_{k+1}\le6P .
\]
The second moment index is already \(k\) at the near join. At the far join use the two ratios starting at \(k-2\), each above \(1/4800\). Thus the starting discrepancy times the height difference costs at most \(72\cdot4800^2 (3/5)^r P/\tau\). At the fixed origin the cost is zero.

## Shorter slow-tail test

If \(p(n-1)\le\Theta P\), the old terminal estimate suffices. Otherwise there is an \(s\in[k+1,k+J]\) with \(p(s+1)\ge .998p(s)\), since \((499/500)^{500}<1/2\) by the reciprocal binomial inequality and \(k+J+1\le n-1\). The ratio persists at every later real argument by log convexity. Integration gives \(q_j\ge .998\) there. No constraint remains from \(s+3\) on.

Put \(p_j=p(j)\), \(u_j=x_j-3p_j/32\). For \(j\ge s+4\), convexity on the left and the bound on the following secant on the right give
\[
 |p(j\pm t)-p_j|\le t(p_{j-1}-p_j)\le tp_j/499 .
\]
Measure either incident cell outwards. Relative to the nominal quadratic \(p_j(3/32-t(1-t)/2)\), the discrepancy is
\[
 (1-t)u_j+t u_{j\pm1}+R(t),\qquad |R(t)|\le tp_j/2994 .
\]
Indeed the shift of the far nominal height costs at most \(3tp_j/(32\cdot499)\). The Green correction costs at most \(p_j(t-t^3)/(6\cdot499)\) by integrating the linear curvature envelope. Since the density is decreasing these two changes have opposite signs.

If \(|u_j|\ge .0015p_j\), this error is below \(.225t|u_j|\) for \(t>0\). Unless some neighbor exceeds \(1.025|u_j|\) in magnitude, both outgoing moments have the strict sign of \(u_j\) by comparison with the nominal cell tilted by \(\pm |u_j|(1-9t/4)\), as in the sixth supplement. Their sum must vanish. Thus some normalized magnitude grows by a factor greater than \(1.025\cdot.998>1.02\). These magnitudes are at most one from \(s+3\) on, by the height bounds. A strictly growing path cannot revisit a site. Since \(.0015(1.02)^{330}>1\), every site from \(H=s+333\) on has normalized discrepancy below .0015. On a rightward cell there the total error is below \((.0015+1/2994)p_j<.002p_j\).

The roots of the true kernels therefore lie strictly in \((.241,.259),(.741,.759)\). Since \(p(n)>.997\Theta P\), the left energy bound changes the sign sets by less than .001 in measure on each of these cells. The artificial solution with the true terminal has its roots in the larger test intervals. For the comparison to terminal zero the cumulative energy through any cut \(j\) from \(H\) to \(n-1\) is bounded by \(-v_j\Delta A_j\). Indeed the adjacent multipliers vanish and the internal products of multiplier and slack differences are nonpositive. If the energy through \(H\) is positive, the tilt comparison forces \(|v_{j+1}|>5|v_j|/4\) throughout. Hence the energy through \(H\) is at most \((4/5)^m P\le\Theta P\). Both needed cells precede this cut. The two boundary errors are each below \(\tau/4\) as before. This proves Theorem 5.

# A certificate that tolerates an incorrect active set

**Theorem 6.** A single window can include a compressed prefix and a proposed set of binding sites. Strict tests on the proposed physical multipliers and complementary slacks can be replaced by a computable error in the depth. The estimate below is linear in negative slack errors when all proposed multipliers are nonnegative.

## Joining without solving two terminal probes

Use a fixed origin, or start at an odd \(b\) with an input interval for \(X_{b-1}\) as in the preceding supplements. There is also the following choice. Take \(b=u+1>0,\ a=b+2r<k,\ q_a\le1/2400\), with \(r\ge1\). Insert the artificial prefix of Theorem 3 on \([b,a]\) with all its interior even constraints. Keep the starting term \((2q_u-1/2)y_b\) and add a second linear term \(\delta y_a\), where
\[
                  |\delta|\le3 q_{a-1}(3/5)^r .
\]
On \([a,n]\) use the physical objective, keeping just the screened interior even sites. The terminal \(n>k\) is odd. In the first two options there is no inserted prefix and we set \(a=b\).

There is a stationary feasible reference with complementary multipliers, the true terminal \(x_n\), and all physical heights from \(a\) on. In the inserted case set \(\delta=X_{a-1}-G(x_a)\), choose the strip minimum with terminal \(x_a\), and use the true heights thereafter. The correction cancels the input difference in precisely the odd row \(a\). For the other choices freeze the true input or use the true fixed origin. No regularity in this unknown correction and no bound on minimizers for other corrections are required.

## Alternating faces

Let \(C\) index the retained interior constraints and \(I\subseteq C\) the trial binding set. At every \(i\in I\) substitute \(y_i=(y_{i-1}+y_{i+1}-M_i)/2\). Each free derivative is the full derivative plus half the full derivatives at eliminated neighbors. It depends only on this and the two adjacent free knots, and is nondecreasing in each. Indeed the basis coefficients on each free interval are nonnegative, including on intervals spanning two cells.

Give the unknown free heights positive-width intervals, use the terminal enclosure of the sixth supplement and hold any fixed origin at zero. At the two alternating corners of the ordered free knots require each tested derivative to be strictly negative at its low coordinate and strictly positive at its high coordinate. Use the greatest allowed input or correction at a low row and the least at a high row. These are the worst choices on the corresponding faces. At the frozen constants and true terminal, minimizing the continuous reduced objective on the free box gives an interior stationary point by the strict derivative signs. This avoids any assumption that an unconstrained Newton iteration reaches the intended stationary point.

At such a point \(y\), set \(u_i=F_i(y)/2\) on \(I\), zero elsewhere. The full stationarity equations now hold, including the two modified odd rows when present. In particular \(F_i(y)=0\) for every retained inactive site, since only even knots were eliminated. Write \(x,D\) for the glued reference and its multipliers. Require valid multiplier and slack signs throughout the artificial prefix. On the physical part allow defects. Use all-low and all-high free heights, extended by substitution, to bound \(u_i\) and the slacks by monotonicity and interval subtraction.

## Local error from a sign interval

For each required trial cell \(j\) let \(g_j>0\) be a certified lower bound on its negative length. Use the all-high kernel, which dominates all trials, taking \(g_j\) from
\((1-A_j-B_j)/2\). Put
\[
 L_i=4\sqrt{\frac1{p(i)g_{i-1}}+\frac1{p(i+1)g_i}} .
\]
Let \(E\) be the total sign disagreement energy from Theorem 4. Then
\[
                         |D_i-u_i|\le L_i\sqrt E
\]
at retained sites whose two widths were tested.

To see this, let \([l,r]\) be the closure of a trial negative interval, possibly clipped at one or both endpoints. On it convex comparison with the quadratic of curvature \(P=p(j+1)\) through the two zeros gives
\[
 |K_y(t)|\ge (P/2)|(t-l)(t-r)|\ge(Pg_j/4)\operatorname{dist}(t,\{l,r\}).
\]
The inequality persists outside. On an exterior side the nearer endpoint is an actual zero, and the convex difference from the quadratic is nonpositive at the other endpoint. The integral of the distance over a set of length \(\mu\) is at least \(\mu^2/8\) by its sublevel lengths. Twice the trial magnitude on the disagreement set therefore costs at least \(Pg_j\mu^2/16\) in that cell. The two incident moment changes, divided by two, are bounded by the sum of the two lengths. Weighted Cauchy--Schwarz proves the assertion.

Write \(B_i^*\) for an upper bound on the physical reference tap. One may use \(M_i+5m_i+m_{i-2}\) by the physical endpoint bounds. For the first site after a free start one can omit the last term because that incoming height is positive by the true pair estimate. Compute upper bounds
\[
 A\ge\sum_{i\in I}(-u_i)_+ B_i^*,\qquad
 T\ge\sum_{i\in C\setminus I}(-\beta_i(y))_+ L_i
\]
using only physical sites, evaluating widths only where needed. The two height arrays have the same fixed data. Summation by parts and complementarity give
\[
 \begin{aligned}
 E&=\sum_{i\in C}(u_i-D_i)(\beta_i(y)-\beta_i(x))\\
 &\le A+\sum_{i\in C\setminus I} D_i(-\beta_i(y))_+
 \le A+T\sqrt E .
 \end{aligned}
\]
Here \(u_i\beta_i(y)=0\) holds even if a guessed sign is wrong. Thus a trial interval for \(u_k\) need only be enlarged on each side by
\[
             \boxed{\ L_k\left(T/2+\sqrt{A+T^2/4}\right).\ }
\]
When both sums vanish no extra width check is necessary. Unretained physical targets already have zero depth. If widths cannot be certified there is also a purely cubic version in writing. Replace \(L_i\) by \((32/p(i+1))^{1/3}\) and \(\sqrt E\) by \(e=E^{1/3}\), obtaining \(e^3\le A+Te\). Any positive \(s\) with \(A+Ts\le s^3\) suffices as an upper bound by subtraction. The implementation uses the interval-length version.

## Two tests of what a certificate means

Newton's method uses the tridiagonal Hessian on a guessed face. A simple root at local free-interval coordinate \(t\) adds \(2vv^{\mathsf T}/|K'|\), \(v=(1-t,t)\), in the two free endpoints. Here \(K'\) is with respect to physical distance. The formula follows by differentiating the sign integral at a transverse crossing. Singular pivots, inaccurate proposals, missing anchors or uncertain signs can cause a retry. The separate verifier locates negative anchors using the sign of the derivative and validates the root brackets with outward arithmetic. Successful returns refer to a single queried site.

At \(k=999444760\), use \(p(t)=e^{-.001t}+2^N e^{-\lambda t}\). The following radii include the rounding of the displayed centers.

|Rate|Binary exponent|Cells|Depth center|Radius|
|---|---|---|---|---|
|13|18743180076|44|.000606985360805|\(9.10\cdot10^{-9}\)|
|13|18743180076|92|.0006069853614212|\(5.50\cdot10^{-13}\)|
|43|62000000000|18|.000683118113010|\(7.15\cdot10^{-9}\)|
|43|62000000000|34|.00068311811370104|\(2.48\cdot10^{-16}\)|

The rate 13 calculations use respectively 12 and 28 artificial pairs, with the correction at \(k-3\). The rate 43 computations start directly at \(k-1\). The lengths count distinct physical cell positions in the accepted window, excluding retries and scalar queries.

For the bank \(e^{-.001t}+348654.77488817e^{-12t}\) at lag two, a 43-cell trial with no eliminated site has a negative lower slack bound. The enlarged certificate still places the depth within \(1.425\cdot10^{-9}\) of zero. On the same record the binding trial proves
\[
                1.9214\cdot10^{-15}<d_2<1.9215\cdot10^{-15}.
\]
Thus even an accurate approximation of zero can give the wrong support if its error is ignored. The executable checks use the actual ball and its midpoint error before any shortened display.

**Adaptive search.** Start by screening the requested site and checking the fourth-power upper bound. Otherwise try a constant input at \(k-1\) if permitted. Also try an origin record for nearby targets or a corrected strip joining at \(k-3\). On retry level \(j\ge0\) take \(9+8j\) cells after the target and, for a corrected strip, \(4+8j\) preceding pairs. Try both activity choices at the target and selected faces of the remaining sites. Increase arithmetic precision and reduce the imposed alternating derivative margins as the window grows. Reject a box whenever the independent error test fails. These schedules are heuristics. The next section supplies a separate termination argument.

# Finite accuracy when the face solve fails

**Theorem 7.** On the finite zero-terminal record of Theorem 5, write \(f\) for the objective including any starting term and \(C\) for the kept constraints. Put
\[
           \Phi(y)=f(y)+\tfrac12\sum_{i\in C}(-\beta_i(y))_+ .
\]
Then \(\min\Phi=\min_{\beta_C\ge0}f\). For any trial, feasible or otherwise, the price \((F_k(y))_+/2\) is within \(4(\epsilon/P)^{1/3}\) of the constrained optimum's multiplier at \(k\) if \(\Phi(y)-\min\Phi\le\epsilon\). In dimension \(d\ge2\), suppose \(R\ge1\) bounds twice the Euclidean norm of some minimizer and \(L\ge1\) is a sup-norm Lipschitz bound. For \(0<\epsilon\le1\), a rational central-cut method needs
\[
                    O(d^2\log(8RL/\epsilon))
\]
calls to an approximate value and supporting-plane oracle. The bound counts oracle calls. It depends on the data size through \(R\) and \(\epsilon\). It gives no uniform precision or elapsed-time bound.

## Proof of the penalty and price bound

At a constrained minimum \(z\), every kept multiplier is \(F_i(z)/2\in[0,1/2]\), since no other constraint involves that even height. Subtract the tangent of \(f\) at \(z\). Pointwise the remainder of the absolute value is twice the trial magnitude on the sign disagreement set and zero elsewhere, up to null sets. The tangent contribution is \(\sum D_i\beta_i(y)\) by stationarity and complementarity. Adding the penalty makes it nonnegative. This proves equality of minima. On each incident cell with mismatch length \(\mu\), the measurable-set inequality of the sixth supplement gives cost at least \(P\mu^3/16\). Cubing the sum of the two lengths therefore gives at most \(64\epsilon/P\). Taking the positive part cannot increase the price error.

Take \(L=n_c+1+2|C|\) for \(n_c\) cells by interpolation, the starting term and the absolute row sum four. With \(\theta=2q_{b-1}\) at a free start and \(1/2\) at the origin, one can take \(R\ge\max(1,8d\sum m_j/\theta)\), summing over retained cells. Indeed the absolute integral \(I\) of the interpolant at a constrained minimum is bounded by \(\sum m_j/\theta\) as in Theorem 4, and each knot has magnitude at most \(4I\).

## Rational central cuts

Use the ellipsoid \(\{c+H^{1/2}v\mid \|v\|_2\le1\}\) with positive definite \(H\). Start at \(0,R^2 I_d\). For \(\|c\|_\infty>2R\) cut toward zero on a largest coordinate. Otherwise obtain an upper value within \(\epsilon/8\), and a rational vector \(g\) within \(\epsilon/(64dR)\) in each coordinate of the slope of an affine minorant tight within \(\epsilon/8\) at \(c\). Keep \(g\cdot(y-c)\le0\), stopping for \(g=0\). Return the queried center with the smallest upper value.

If every queried center so far has gap greater than \(\epsilon/2\), all cuts retain the ball of radius \(\epsilon/(8L)\) about the chosen minimizer. Indeed all points there have gap at most \(\epsilon/8\), norm at most \(R\), and the directional rounding cost is at most \(3\epsilon/64\). Thus the directional product is strictly negative and a zero direction cannot occur. Once a center of gap at most \(\epsilon/2\) has been queried, selecting by upper values suffices.

For nonzero direction set \(w=Hg,\ s=g^{\mathsf T}w\). The ideal update is
\[
 c_*=c-\frac{w}{(d+1)\sqrt{s}},\qquad
 H_*=\frac{d^2}{d^2-1}\left(H-\frac{2ww^{\mathsf T}}{(d+1)s}\right).
\]
In unit coordinates with the first axis along the cut normal, the new radii are \(d/(d+1)\) and \(d/\sqrt{d^2-1}\) transversely. For first coordinate \(v\in[-1,0]\), the new squared norm is at most \(1+2(d+1)v(v+1)/d^2\le1\). The log volume ratio is at most \(-1/(2d)\). Indeed the ratio is
\((1-1/d)^{-(d-1)/2}(1+1/d)^{-(d+1)/2}\). For \(0\le t<1\) the function \((1-t)\log(1-t)+(1+t)\log(1+t)\) is at least \(t^2\) by its second derivative.

Approximate \(1/\sqrt s\) by a dyadic with relative error at most \(1/(8d)\) using integer square root. The center displacement in the \(H_*\) metric is at most \(1/(8d^2)\). Inflate the radii by \(1+1/(8d^2)\). At step \(j\) starting with zero, round every entry of this inflated matrix down to a multiple of
\[
                     h=4^{-\lceil 2(j+1)/d\rceil}/(16d^3)
\]
and add \(dh I_d\). The resulting matrix dominates the inflated matrix and exceeds it by at most \(2dh I_d\), by the absolute row sum bound. The ideal least eigenvalue is at least \(4^{-\lceil 2(j+1)/d\rceil}\), since \(H_*\ge(d/(d+1))^2H\) and \((1+1/d)^d<4\). Rounding thus adds a relative matrix factor at most \(1+1/(8d^2)\). The total log volume change is at most
\[
                -1/(2d)+1/(8d)+1/(16d)<-1/(4d).
\]
After at least \(4d^2\log_2(8RL/\epsilon)\) cuts the retained ball would be too large. This proves termination and the gap bound. The code rounds the iteration count upwards using integer bit lengths.

## Executable accuracy and scope

On each dyadic panel, negative endpoints certify negativity by the chord. A positive endpoint with an outward minimum certified by its derivative gives positivity by the tangent. Integrate on resolved panels with the exponential primitive. On unresolved panels charge the complete width to each moment and the width times a magnitude bound to the value. The endpoint magnitude plus width times the sum of the absolute endpoint derivatives suffices. On an ambiguous penalty row choose either affine branch and include the whole possible value loss. The resulting sum of branches and tangent planes to the cell integrals is a global minorant. The value enclosure covers both the actual objective and its minorant at the center. Rounding the slope midpoints gives the required rational directions.

The code checks the radii and increases ball precision on failure. At fixed data the target panel width is positive. Below any fixed subdivision depth, sufficiently accurate evaluations settle every strict comparison. At most two zeros per cell and monotonicity of its derivative leave only a bounded number of uncertain panels per level in the exact limit, including panels incident to an exact zero. More explicitly, away from the panels containing a root or the unique minimum, a negative panel passes by its endpoints and a positive panel by the endpoint nearest the minimum. Endpoints at zero can be charged on either side. Thus the temporary panel budget increasing with precision eventually suffices. If the requested width falls exactly on a subdivision scale, allowing one further subdivision suffices. The terminal enclosure tests on total radii are decisive because the panel widths use a safety factor of 4096 and \(|K|\le 2R+p(0)\) on the queried cube. Indeed at most six unresolved panels per cell have width at most \(\epsilon/[4096 n_c d R(1+8R+p(0))]\), and on them the magnitude cap can also be bounded using \(|K'|\le4R+p(0)\). All other rounding errors and ambiguous hinge losses tend to zero. This argument assumes arbitrarily extensible arithmetic and storage.

The driver chooses \(\epsilon\le\min(1,\Theta P)\). The two boundary errors cost less than \(\tau/2\) together, the finite gap costs at most \(\tau/4\), and the final midpoint evaluation costs less than \(\tau/8\). It may shorten the record when the direct terminal density test already succeeds. The dimension guarantee holds even if that shortcut fails.

Use adapt.py for the bounded search and soft.py to replay the returned certificate. A failed search gives no decision. The separate guarantee.py selects the general record and calls cuts.py with an explicit allocation limit. It checks the limit before constructing a dense ellipsoid. The proof supplies a finite procedure with unrestricted resources. The dense fallback can still be expensive even on short records. Exact width ties remain separate.

