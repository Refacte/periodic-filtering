# What a clipped interval costs

Consider a unit cell. For a kernel \(Y\) with \(Y''\ge P>0\), let its negative set have closure \([l,r]\) of length \(h>0\). We ignore endpoints of measure zero. Let \(S\) be the symmetric difference with any other interval, possibly empty, of length \(k\). Put \(\mu=|S|\). These are local statements. They require no bounds on the endpoint slopes.

**Theorem 8.** With \(c=(\sqrt[3]{2}-1)/2\), one has
\[
  2\int_S |Y|\ge cPh\mu^2.
\]
If the other interval is the negative set of \(X\) with \(X''\ge P\), then
\[
  2\int_S (|Y|+|X|)\ge \tfrac14 P(h+k)\mu^2 .
\]
Both constants are optimal in this curvature class.

**Proof.** In Theorem 6 the two zeros in the comparison belong to the polynomial \(Q(t)=P(t-l)(t-r)/2\). At a clipped endpoint the kernel can be strictly negative. The convex function \(Y-Q\) is nonpositive at both endpoints. On any nonempty exterior side it vanishes at the nearer endpoint. Secant monotonicity therefore gives \(Y-Q\ge0\) outside. In particular \(|Y|\ge |Q|\) throughout. For strips of length \(a\) touching an endpoint, integration of \(2|Q|/P\) gives respectively
\[
 I_h(a)=ha^2/2-a^3/3\quad(0\le a\le h),\qquad
 O_h(a)=ha^2/2+a^3/3
\]
inside and outside. Exterior strips moved further away cost at least as much.

For two overlapping intervals the lengths \(a,b\) between corresponding ends sum to \(\mu\). On each of the two strips the inside and outside cubics cancel, giving at least \((h+k)(a^2+b^2)/2\) after division by \(P\). For separated nonempty intervals discard the gap between them. The lower bound is then
\[
 I_h(h)+O_k(h)+I_k(k)+O_h(k)=(h+k)(h^2+k^2)/2.
\]
Both bounds suffice. If \(X\ge0\), at a minimum \(z\) on the cell we have \(X(t)\ge P(t-z)^2/2\) even at a boundary minimum. This contributes at least \(h^3/12\) to \(I_h(h)=h^3/6\). Concentric quadratics of curvature \(P\) with different negative widths give equality in the two-kernel estimate.

For the one-kernel estimate two inside strips cost at least
\[
 h\mu^2/2-\mu^3/3-ab(h-\mu)\ge h\mu^2/6.
\]
Two exterior strips cost at least \(h\mu^2/4\). For a mixed pair with inside width \(a\) and exterior width \(b\), use \(I_h(a)+O_h(b)\). This also covers separated intervals by taking \(a=h\). Subtract \(ch\mu^2\). The result is nondecreasing in \(h\ge a\) since \(c<1/4\). At \(h=a\), six times the difference is
\[
    (\mu-\sqrt[3]{2}\,a)^2(2\mu+\sqrt[3]{2}\,a).
\]
Equality is possible for the comparison quadratic and an abutting interval of length \((\sqrt[3]{2}-1)h\), taking \(h\) small enough to fit.

**Consequence.** In Theorem 6 replace 4 in every \(L_i\) by 2. Each sign moment changes by at most twice the disagreement length. Sum the two lengths by weighted Cauchy--Schwarz using the second bound and \(h\ge g_j\). This affects both the target and all wrong-slack charges. If \(A=0\) the enlargement is divided by four. The one-sided equality case rules out a lower bound \(Ph\mu^2/4\) for the trial contribution alone. The local sharpness examples need not occur in an optimal bank.

# A finite dual with two moments per cell

Use local knots \(0,\ldots,n\) beginning at absolute site \(b\), with \(b=0\) or positive odd and \(b+n\) odd. Translate all cell and hat indices accordingly. Fix \(y_n=0\). Fix \(y_0=0\) at the origin, otherwise include \((\theta-1/2)y_0\) in the objective, \(0<\theta\le1/2\). Set \(\theta=1/2\) at a fixed origin. Write \(Y_j=K_j+(1-t)y_j+t y_{j+1}\), where \(K_j\) has zero endpoints and curvature \(p(b+j+t)\). Write \(P_j=p(b+j+1)\), and \(m_j=\int_0^1 t p(b+j+t)\,dt\). Thus \(\int |K_j|\le m_j/2\) by integrating the Green kernel. Keep any subset \(C\) of interior sites of even absolute index. The tap is \(\beta_i=M_i+2y_i-y_{i-1}-y_{i+1}\) with \(M_i\) the full hat integral. Thus \(\Phi=\sum_{j<n}\int |Y_j|+(\theta-1/2)y_0+\tfrac12\sum_{i\in C}(-\beta_i)_+\) as in Theorem 7.

**Theorem 9.** The minimum of \(\Phi\) is the maximum of
\[
 D=\sum_{j<n}\int_0^1\sigma_j K_j-\sum_{i\in C}u_iM_i .
\]
Here \(0\le u_i\le1/2\) on \(C\), with zeros elsewhere. Each \(\sigma_j\) equals 1 except on a single interval where it equals \(-1\). Its shifted moments
\[
 p_j^*=\tfrac12+\int(1-t)\sigma_j,\qquad q_j^*=\tfrac12+\int t\sigma_j
\]
are the only cell variables. They lie in the region
\[
   0\le p_j^*,q_j^*\le1,\qquad (p_j^*+q_j^*)^2\le4\min(p_j^*,q_j^*).
\]
Require exactly
\[
 p_j^*+q_{j-1}^*=1+2u_j-u_{j-1}-u_{j+1}\quad(0<j<n),
 \qquad p_0^*=1-\theta-u_1\quad(b>0).
\]
With a fixed origin omit the last equation. For any trial, the gap \(\Phi(y)-D\) equals
\[
 G=\sum_{j<n}\int (|Y_j|-\sigma_j Y_j)
 +\sum_{i\in C}\big[u_i(\beta_i)_++(1/2-u_i)(-\beta_i)_+\big].
\]
All terms can be bounded locally. In particular \(G\) pays for the price estimate in Theorem 7.

**Proof.** First allow measurable \(|\sigma|\le1\). For a moment pair \(p^*,q^*\), the density \((1-\sigma)/2\) has mass \(g=1-(p^*+q^*)/2\) and first moment \((1-q^*)/2\). At fixed mass, filling from the left minimizes this moment, since moving any mass past \(g\) increases the integral of \(t-g\). Reflect for the maximum. Hence
\[
       g^2\le 1-q^*\le 2g-g^2 ,
\]
equivalent to the displayed quadratic conditions in the unit square. If \(g>0\) use the interval of length \(g\) centered at \((1-q^*)/(2g)\). If \(g=0\) use the empty interval. This realizes both moments. It maximizes \(\int \sigma K\) for those moments. Indeed subtract from \(K\) the chord through the two interval endpoints, which leaves comparisons unchanged. The remaining function is nonpositive inside and nonnegative outside. Thus its sign gives the maximum. The maximized value is concave in the two moments by mixing densities before compressing them.

Expansion cancels every free height by the balances, giving the nonnegative gap identity. At a constrained minimum take the cell signs and the complementary multipliers of Theorem 7. These obey the balances and make every term zero. For general records existence follows as there from the integral bound and the strictly feasible zero heights. More explicitly the absolute integral of the linear interpolant is at least \(|y_0|/2\) when summed over a record ending in zero, by the alternating signed cell integrals. This gives coercivity since \(\theta>0\). Slater's condition applies to the retained taps.

For a trial negative interval \([l,r]\) and a dual interval \([a,z]\) the cell loss is
\[
                2\left(\int_r^z Y-\int_l^a Y\right).
\]
Use oriented integrals and coincident endpoints for an empty interval. These differences avoid subtracting two full objective values. A poor guessed face need not be kept. Replacing \(y_i\) by \(\max(y_i,(y_{i-1}+y_{i+1}-M_i)/2)\) on \(C\) makes all these taps feasible independently, since adjacent retained sites are impossible. Keep the dual, recompute the gap and use the better certified result. Projection need not improve the gap.

## Finding balanced moments in boxes

With \(u\) fixed, put \(f(v)=(1-\sqrt{1-v})^2\) and \(g_1(v)=2\sqrt v-v\). These increasing functions are inverses on the unit interval. Given \(p^*=v\), the allowed \(q^*\) range is \([f(v),g_1(v)]\). For \(v\) in \([L,H]\) the full range is \([f(L),g_1(H)]\) by continuity. Intersect each left box with the balance right side minus the previous reachable right interval. At the first site apply only the appropriate starting condition. Propagate this range and intersect with the current right box. Backtrack from any final value, using the symmetric rule for a prescribed right moment. Each choice determines the preceding right moment by balance. This proves exact feasibility or infeasibility in a linear number of real operations including square roots. Using inward dyadic approximations can lose a solution, so failure of the rational search gives no decision.

# Repairing a residual without solving a linear system

Drop the moment equalities of Theorem 9 temporarily and let \(r\) be their left sides minus their right sides, with zero at a fixed start. Extend \(D\) to the resulting data by its same formula, allowing arbitrary \(|\sigma|\le1\). Then \(D+r\cdot y\le\Phi(y)\). Write \(U=\tfrac12\sum_{j<n}m_j\), \(\delta=\|r\|_\infty\).

**Theorem 10.** Such data give an exactly feasible interval dual of value at least \(D-6U\delta/\theta\). In dimension \(d\) take \(R\ge12U/\theta\). In \(s^2\) exact supporting-plane steps, for any positive integer \(s\), one can produce a trial and a feasible dual with
\[
                          G\le 2dR/s .
\]
The iterative state requires \(O(n)\) scalars in addition to the bank. No bound independent of the scale or conditioning is claimed.

**Proof.** A strictly interior choice for the cell functions is
\(\sigma_j^0=(-1)^j(1-2\theta)\) with all multipliers zero. It satisfies every required equality. Put
\[
 \lambda=\frac{2\delta}{\theta+2\delta},\qquad
 \widetilde\sigma_j=(1-\lambda)(\sigma_j-r_j(4-6t))+\lambda\sigma_j^0,\qquad
 \widetilde u=(1-\lambda)u .
\]
The two integrals of \(4-6t\) against \(1-t,t\) are 1 and 0. Thus each subtraction fixes just one row. Its possible excess \(4(1-\lambda)\delta\) is covered by \(2\lambda\theta\). Compress the functions by Theorem 9, retaining the repaired moments and increasing or preserving the value. Since \(D\le U\) and the interior value is at least \(-U\), the loss is at most
\[
    2\lambda U+4(1-\lambda)U\delta\le 6U\delta/\theta .
\]
Only the previous right moment is needed when reconstructing the next left one.

Start at \(y^1=0\). At each trial use its sign functions and a maximizing penalty branch, \(u_i=1/2\) on negative taps and zero otherwise. Thus \(D_t+r^t\cdot y^t=\Phi(y^t)\). Each free component of \(r^t\) has magnitude at most two by parity and the moment bounds. With step \(\alpha=R/(2s)\), clip \(y^t-\alpha r^t\) coordinatewise to \([-R,R]\) to get the next free coordinates. For any vector \(z\) in the cube, expanding the square before clipping gives
\[
 2\alpha r^t\cdot(y^t-z)
 \le \|y^t-z\|_2^2-\|y^{t+1}-z\|_2^2+4d\alpha^2 .
\]
Average over the \(s^2\) trials before each update. By convexity and telescoping, choosing \(z_i=-R\operatorname{sgn}\bar r_i\),
\[
 \Phi(\bar y)\le\bar D-R\|\bar r\|_1+2dR/s .
\]
The average of the functions and multipliers has precisely the averaged residual and intercept. Repair costs at most \(6U\|\bar r\|_1/\theta\), proving the bound. Store only running sums of heights, moments and multipliers. In particular the optimum need never be located in the cube to justify this argument.

## A finite precision stopping rule

Permit support loss at most \(dR/s\) at each trial, using exact rational interval endpoints and penalty branches. In the update only, use a rational \(\hat\theta\in(0,1/2]\) within \(1/(8s)\) of the true input. The same component bound holds. The cost of replacing the slope in the comparison with \(z\) is at most \(2R/(8s)\) per trial. Compute the averaged residual with the true input. For strict margins choose mixing odds
\[
 \frac{\lambda}{1-\lambda}=\frac{4(\delta+\xi)}{\theta},\qquad 0<\xi\le 1/s .
\]
The loss is at most \(10U\delta/\theta+8U\xi/\theta\). Since \(d\ge1\), the resulting gap is strictly below \(4dR/s\). One can round the odds up slightly, or use strict outward bounds for \(\delta\) and \(\theta\) with the effective \(\xi\) still in this range. The correction uses the true input in the recovered left moment.

For a prescribed positive gap tolerance choose rational \(R\) by strict upper bounds and then \(s\) with \(4dR/s\) strictly smaller than the tolerance. Support losses can be tested directly by the cell integrals of Theorem 7 and the two hinge values. Rational intervals approximating each sign interval give arbitrarily small losses by continuity in their endpoints, including empty and full intervals. A finite search with increasing precision is possible by enumerating rational candidates and precision together at each step. Freeze each accepted rational choice. The positive mixing margin puts the repaired moment pairs strictly inside the moment region. Indeed any bounded perturbation small enough preserves the function bound, and \(4-6t\) and its reflection perturb the moments independently. Consequently outward tests of the inequalities and of the final strict gap succeed at sufficient precision.

The reference implementation uses a bounded proposal and a separate verifier. It can reject at a chosen precision. The enumeration argument supplies a terminating fallback in principle. A verification pass evaluates one cell at a time and keeps at most linear storage in the record length, aside from input, scalar precision, screening and local integration workspace. An \(N\)-pole value at one point costs \(O(N)\) scalar operations counting an exponential as one. Neither an iteration advantage over central cuts nor a uniform bit bound follows.

# A checked depth on the half-line

A small gap on a zero-terminal record can certify the wrong number for the half-line if used without a boundary allowance. We now allow \(y_n\) to be arbitrary. Write \(X\) for the reference kernels of Theorem 6, \(x\) for their heights and \(D_i^x\) for complementary depths. Use the physical screen and include every candidate inside the physical window. Keep all interior even constraints on any inserted prefix. Let the queried site \(t_*=k-b\in C\) lie strictly after the join \(a\).

Use one of the following conventions, writing \(\rho_i=m_{i+1}/m_i\) in local indices. In the two free cases use \(\theta=2\rho_{-1}\).

* At the fixed origin take \(a=0,\ \omega=0\).
* At a direct odd start require \(2400\rho_{-1}\le1\). Set \(a=0\). If \([0,B]\) bounds the incoming moment, take \(\omega=\max(\theta,|B-\theta|)\). Use \(B=12\rho_{-1}\), improved to \(6\rho_{-1}\) if \(b\ge3\) and \(2400\rho_{-2}\le1\), or \(3\rho_{-1}\) if \(2400\rho_0\le1\), by the earlier input bounds.
* With the prefix of Theorem 6 take \(b>0,\ a=2r>0,\ 2400\rho_a\le1\) and \(\omega=3\rho_{a-1}(3/5)^r\). The correction acts at \(a\).

Write \(v_i=y_i-x_i\). At an odd join use \(V_a=\max(|y_a|,|y_a-2m_a|)\) by positivity and the physical upper bound. At the origin take \(V_0=0\). For \(i>a\) put \(W_i=\max(|y_i+m_{i-1}|,|y_i-2m_i|)\). Use the dual balances of Theorem 9 unchanged. Let \(G\) denote the sum of nonnegative losses there, even when \(y_n\ne0\).

**Theorem 11.** Define the cumulative loss
\[
 H_j=\sum_{i<j}\int\big(|Y_i|-\operatorname{sgn}(X_i)Y_i+|X_i|-\sigma_i X_i\big).
\]
Then \(H_n\le G+\omega V_a+3W_n/2\). For any \(h>\max C\) with \(h<n\), suppose every cell \(h\le j<n\) has trial roots \(l_j,r_j\) in \([.24,.26],[.74,.76]\) and \(P_j\ge.98p(b+j)\). Let \(A_j^\sigma=\int(1-t)\sigma_j\), and similarly for the signs of \(X,Y\). Put
\[
 T_h=\max_{h\le j<n}W_j|A_j^\sigma-A_j^Y|,\qquad Z=(4/5)^{n-h}W_n .
\]
Then
\[
 H_h\le G+\omega V_a+T_h+
 Z\min\{1,40Z/[P_h(r_h-l_h)]\}.
\]
Both bounds control the target depth from either the trial sign moments or the dual multiplier.

**Proof.** Subtract the trial cell losses from the summands of \(H_j\). This leaves the integral of \((\sigma_i-\operatorname{sgn}X_i)(Y_i-X_i)\). Write \(B_i^\sigma=\int t\sigma_i\) and similarly for \(X\). On summing the affine differences to any cut \(j>\max C\), balance gives the interior products
\((u_i-D_i^x)(\beta_i(y)-\beta_i(x))\). Each is bounded above by its hinge charge by complementarity and \(0\le D_i^x\le1/2\). At the left the only unmatched force costs at most \(\omega V_a\). At the right retain
\[
 v_j(B_{j-1}^\sigma-B_{j-1}^X+u_{j-1}-D_{j-1}^x).
\]
In particular \(j-1\) need not be inactive. At \(n\) use the absolute bound \(3W_n/2\). At an interior cut balance in row \(j\) makes the term \(-v_j(A_j^\sigma-A_j^X)\), since \(j,j+1\) have zero multipliers. The full \(G\) bounds all charges in this truncated sum.

If \(H_h>G+\omega V_a+T_h\), monotonicity of \(H_j\) implies \(v_j(A_j^Y-A_j^X)<0\) on every tested cell. The one-cell tilt comparison of the sixth supplement gives \(|v_{j+1}|>5|v_j|/4\). Thus \(|v_h|\le Z,\ |v_{h+1}|\le5Z/4\). A sign mismatch there requires \(|Y_h|\le5Z/4\). By the comparison polynomial of Theorem 8 this confines the mismatch to distance at most \(5Z/[P_h(r_h-l_h)]\) from a trial root. Twice the length gives the factor 40, and the absolute moment difference is also at most one. Apply the cut inequality at \(h\).

## Reading two prices and improving the left bound

Let \(H\) be the accepted upper bound. For the two cells incident to the query, put \(g_i=r_i-l_i\) if a nonempty trial negative interval was verified. Write \(\widehat d=(B^Y_{t_*-1}+A^Y_{t_*})_+/2\). Both \(\widehat d\) and \(u_{t_*}\) differ from \(D^x_{t_*}\) by at most \(4(H/P_{t_*})^{1/3}\), by the measurable-set estimate of Theorem 7 applied to the two parts of the loss separately. For the second price compare the true signs with \(\sigma\), using exact balance at the even query. In the finite problem both losses also sum to at most \(G\) by the same argument with both boundary terms zero.

For the first price Theorem 8 improves the radius to the smaller of that bound and
\[
 \sqrt{\frac Hc\left(\frac1{P_{t_*-1}g_{t_*-1}}+
                         \frac1{P_{t_*}g_{t_*}}\right)}
\]
when both lengths are positive. For the second, replace the two lengths by lower bounds on true negative lengths. One can use the dual negative length minus \((16H/P_i)^{1/3}\) when positive, by the same measurable-set estimate. Intersect the two price intervals.

For a backwards update on any cell before the cut with \(g_i>0\), set \(\mu=\sqrt{H/(cP_i g_i)}\). This bounds the mismatch length with the true sign. If a trial root \(z\) has adjacent opposite sign intervals both longer than \(\mu\), there is a true zero within \(\mu\). Indeed take any slightly larger admissible length on both sides, find sign agreement on each and pass to the limit. At that zero the affine difference is bounded by \(\mu S_z\), where \(S_z=\sup_{|t-z|\le\mu}|Y'_i(t)|\). The two extreme derivatives suffice. Hence
\[
 |v_i|\le\frac{\mu S_z+(z+\mu)V_{i+1}}{1-z-\mu}.
\]
With two usable roots \(l,r\), \(r-l>2\mu\), interpolation at the two true zeros also gives the independent bound
\[
              |v_i|\le\mu\,\frac{(r+\mu)S_l+(l+\mu)S_r}{r-l-2\mu}.
\]
Take minima with the old bounds and propagate only to the physical join. Reinsert the improved \(V_a\) in the same inequality. Every finite number of passes is valid without assuming convergence.

# Numerical checks and boundaries of the guarantee

The file sparsedual.py takes a single height vector. The tests use the slowest component evaluated at the requested site as a common unit for heights, curvature, hat masses and gaps. Prices are invariant under this rescaling. By default the trial signs propose the right moments, and the positive incident prices clipped to the multiplier box propose the multipliers. Reconstruct the left moments by balance. If needed, mix toward the interior moments of Theorem 10 and retest all moment inequalities. The verifier also accepts explicit dual data. Only the checked inequalities and exact balance formulas are used for acceptance.

For a negative interval \([l,r]\) the shifted moments are \(1-(r-l)(2-l-r)\) and \(1-(r-l)(l+r)\). Isolate a negative point by derivative bisection and then enclose both ends by sign bisection. Charge uncertainty with outward arithmetic. If the first search fails, use the panel integrator of Theorem 7. If a trial length is unavailable the general cubic estimate remains applicable. All input numbers are integers or exact rational strings. The comparison with a requested radius includes decimal rounding of the center.

**Selected results.** Use the banks of the ninth supplement. The first three rows query lag two. The first uses \(e^{-.001t}+4000000e^{-12t}\), the next two use \(348654.77488817\) for the fast amplitude. For the last two rows take \(k=999444760\) and fast amplitudes \(2^{18743180076},2^{62000000000}\), respectively.

|Rate|Problem|Cells|Center|Radius|
|---|---|---|---|---|
|12|finite|15|.000612818858035266833947|\(2.5\cdot10^{-24}\)|
|12|finite, projected|45|\(1.45\cdot10^{-12}\)|\(3.01\cdot10^{-11}\)|
|12|half-line|199|\(1.92146\cdot10^{-15}\)|\(1.831\cdot10^{-17}\)|
|13|finite|24|.000637376885229044311477|\(2.8\cdot10^{-24}\)|
|43|half-line|208|.00068311811370105|\(1.036\cdot10^{-12}\)|

The projected row starts from an incorrect inactive guess with computed radius above \(10^{-5}\). The next row proves a strictly positive depth on the half-line. It uses a separate trial. For rate 13 the half-line value from Theorem 6 is within \(5.50\cdot10^{-13}\) of .0006069853614212, far outside the displayed finite interval. That finite problem has an artificial incoming force as well as a fixed terminal. The ninth test uses four inserted pairs with this bank. Its local loss is below \(2\cdot10^{-55}\), but the computed left allowance alone exceeds 8000. Its half-line certificate is uninformative. The earlier corner method remains preferable on several of these records.

Run sparsetest.py to replay the nine records in sparse.json, increase precision on eight, and test malformed inputs, the moment path solver and the bounded averaging implementation in sparsepath.py. The earlier 43-cell soft test, with the coefficient of Theorem 8, encloses the depth within \(3.561\cdot10^{-10}\) of zero. The independent roundcheck.py tests 2356 consecutive queried matrix transitions of Theorem 7, including signed floors and the compensated metric. These computations check examples. The error guarantees use the written proofs and the stated arithmetic assumptions.

