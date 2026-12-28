# Absolute bounds for the logarithmic multipliers

We use only the critical trajectory, the local equations and the formal identification of the logarithmic multipliers. See [Identity-review105, Part IV](Identity-review105.md), [Horn109](Horn109.md), [Local112, Parts 2–3](Local112.md) and [MultiAudit115](MultiAudit115.md). The construction bounds the actual logarithmic factors. It provides no bound on the regular part of the Borel transform at radius 1.10.

## 1. Spatial majorant

Take \(\kappa=10^{-14}, D=10^{50}, W_j=100D^{j-1}\sqrt{j!}\). Then \(|f_j(h)|_\infty\le W_j\) on \(|h|\le\kappa/j\) in the zero cubic gauge.

Indeed [scale125](../computations/scale125.py) checks Wiener norms below ten for the rate, \(\beta\) and \(T=\epsilon C_3\) in [GaugeReview116](GaugeReview116.md), with \(T(0)>.20\). They use the even variable \(u=1-\sqrt{1-(e^{-h}-1)/R}\) with \(R>.2\), on a radius exceeding one. For \(|h|\le10^{-9}\) each changes by at most \(100|h|\) since \(|u|\le10|h|\). Thus \(|\sigma|=|(2\beta-1)/h|\le200\) there. Cauchy and the critical value give \(|\sigma|<2.01\) on \(|h|\le\kappa\). The square formula gives \(|\ell_*|<3\), hence the first eigenvector fits \(W_1\).

Use the raw rows of GaugeReview116 with \(z=-e^{-h/2}\). At \(x=0\) the determinant costs more than .01 in modulus at zero mesh by direct substitution of \(.95750<\alpha_0<.95751\). For \(|h|\le\kappa\) the changes of rate and \(\chi\) are below \(10^{-12},2\cdot10^{-12}\), so the determinant changes by less than \(10^{-6}\) by the product rule. Its two roots in \(x\) are \(z,-1/(e^{-4\alpha}e^{-h/2})\).
For \(j\ge2,\ x=z^j,\ |h|=\kappa/j\) the second normalized factor has modulus greater than .9 and the first at least \(\kappa/8\) by the exponential series at \(-(j-1)h/2\). The adjugate costs below \(10^3\), so \(10^{22}\) suffices for the inverse. The order-by-order normalization removes all apparent poles at zero and the factorization excludes other poles inside.

On \(|s|=.01/\sqrt j\) the ratio equation of [InfinityCheck114](InfinityCheck114.md) gives \(|X_h(s)/s|\le e^{|h|/2+4|s|^2}\). On \(|w-1|\le.1\) its right side has derivative below .001 and \(|D_h|<1.23\). Comparing to \(w=e^h\) at zero gives \(|w-e^h|\le1.24|s|^2\), then use \(X_h=-s/\sqrt w\). Each shifted term from \(k<j\) costs at most \(2(100\sqrt j)^{j-k}\) per unit input. With \(k!/j!\le(e/j)^{j-k}\) the total off-diagonal cost divided by \(W_j\) is at most \(2v^2/(1-v)\), \(v=200/D\), by oddness. All shifted coefficients of orders \(i<j\) cost below \(4W_i\).

On the state bidisk of radius \(1/4\) both raw blocks together have coefficient sum in order \(p\) below \(10^6 8^p\), by the elementary formulas and Cauchy with \(p+1\le2^p\). Use the square-root factorial convolution inequality of Identity-review105. Including the linear shift, the cost after division by \(W_j\) is bounded by
\[
 10^6(2v^2/(1-v)+32(12800/D)/(1-12800/D)).
\]
Even after multiplication by \(10^{22}\) this is below one. Apply the maximum principle to finish the induction.

## 2. A family of short analytic disks

For \(n\ge1\) set
\[
 m=10^{400}n,\quad L=2n+1000,\quad
 \rho_m=10^{-3500}/m,\qquad r_n=10^{-35000}/n.
\]
At first use \(|\epsilon|\le \rho_m\), so \(|h|\le2\rho_m\). On the complex orbit use \(56\le-\Im Y\le87,\ |\Re Y|\le5\), and on the real corridor use the spatial disk of radius \(2^{-24}\) about the critical position down to site 100. All cuts are even. The spatial truncations \(F_L,F_{60}\) use the exact analytic coefficients. The longer chart is used at the ends only. Retain the full outgoing time when changing charts or length.

On \(|s|\le.25\), Part 1 and Cauchy on the mesh disks give
\[
 |F_{60}(s,h)-F_{60}(s,0)|+
 |\partial_s F_{60}(s,h)-\partial_s F_{60}(s,0)|
 \le 10^{3150}|h|.
\]
On the .2 circle the spatial defect differs from the critical one by at most \(10^{3200}|h|\) by the product rule, the critical sums through .27, and the ratio equation at the same spatial argument. The shifted argument stays inside .22. The difference vanishes through degree 60 for each mesh. By Schwarz and Horn109 the total defect at smaller arguments is at most
\[
 (4\cdot10^{-25}+10^{3200}|h|)(5|s|)^{61}.
\]
This estimate avoids a constant error at every site.

At either end, including \(.9m\le |j|\le2m+2\), the time argument satisfies \(|s|\le2/\sqrt m\). The bound on successive majorant ratios gives
\[
 |F_L-F_{60}|\le 10^{3120}m^{-61/2},\qquad
 |F'_L-F'_{60}|\le10^{3130}m^{-30}.
\]
On \(|s|=1/(4D\sqrt L)\) both the chart and its shift are bounded by one by the same ratio estimate, using \(|X_h|\le2|s|\). The residual costs below \(10^5\) and vanishes through degree \(L\). Since \(8D\sqrt{L/m}<10^{-130}\), both the end residual and the difference between the two consecutive charts at the same argument are less than
\[
                         \Delta_n=10^{-130L}.
\]
For the difference sum the last two terms using Part 1. For the defect use Schwarz and the extra order. The mesh disks of both charts contain the parameters used here.

## 3. Incoming, outgoing and common cuts

Start at the right site \(m\) with \(F_L\) at the prescribed time. As in MultiAudit115 write each state as the short chart evaluated at the time shifted by \(d_j\), plus the physical fast column times \(b_j\). Give right-hand sides the norm \(G=\sum_j R_j^{3/2}|g_j|_\infty\), \(R_j=\max(56,|Y+j|/2)\). The scalar time solution and its continued logarithm are as in that proof. The same bounds apply on the real corridor since \(Y+100\) has real part above 101 and the critical real time root is above 100 in real part. On this corridor take \(R_j=\max(50,|Y+j|/2)\). In both cases \(|s|\le.145\), and the short-chart inverse and fast bounds are valid through .2 by Horn109.

More explicitly, \(1.005/\sqrt{R_j}\) suffices also with the time shifts of modulus .01. Multiplying the defect bound by \(R_j^{3/2}\) and summing gives less than \(10^{-23}\), even with \(400\cdot50^{3/2}(25/50)^{30}\) for the normalized sum and an extra factor two from \(1.005^{61}\). The coefficient and derivative changes in Part 2 are far below the ones in MultiAudit115. For the local nonlinear bound use the .2 disk and the .27 critical sums on the auxiliary increment disk .01. The state remains below one and \(10^5\) still bounds the blocks there. With \(G\le10^{-18}\) the recurrence for the maximum of spatial increment and fast norm is bounded by \(5E_j+|b_{j+1}|/4\), where \(E_j\) includes defect and local forcing. The initial long chart adds less than \(10^{-100}\) in weighted coordinates. Indeed the chart inverse in state variables has norm below \(10^8\) by the current matrix bound, then time conversion costs at most \(100R_m^{3/2}\) with the site weight here. The weighted sum of spatial increments is below \(8\cdot10^{-18}\) by the ratio 1.04. The total time change is below \(10^{-14}\). All steps are holomorphic on the selected branches.

On the last \(m/20\) steps switch to the long chart on that end. Its derivative difference and the same local inverse put it in the preceding regime. Here the nonlinear estimate needs a shrinking argument disk. The bound on \(F_L-F_{60}\) also holds for \(|s|\le3/\sqrt m\) since \(200D^{60}61!\,3^{61}<10^{3120}\). Cauchy on \(|s|\le 2/\sqrt m\) gives derivative errors at most \(10^{3120}m^{-30}\) and \(2\cdot10^{3120}m^{-59/2}\) for the first two derivatives. The initial weighted fast norm is below \(9\cdot10^{-18}\), by the original weighted estimate and the negligible change of frame. At these sites the time argument is below \(1.5/\sqrt m\) by the end estimate in MultiAudit115. On increments of radius \(1/(4\sqrt m)\) the short chart nonlinear estimate plus the preceding two derivative errors gives the same relaxed recurrence with constants 5 and \(1/4\). Its partial weighted sums stay below \(10^{-15}\) by the neighbor ratio, so all actual increments stay strictly inside that ball since the site weights exceed \((m/3)^{3/2}\). This proves the induction. For the forcing comparison one uses the short chart through the whole segment, converting the time and fast coordinate at the final site alone. Its final value for an unforced orbit is less than \(10\Delta_n\) by geometric contraction, using \(4^{-\lfloor m/20\rfloor}<\Delta_n\). Let the time returned at \(-m\) be the time coordinate in this long chart with the fast coordinate separated. Recover the time by continuing from the short chart, including the entire accumulated shift.

Compare with \(n+1\) on the smaller mesh disk. Extend the shorter orbit by its incoming and translated outgoing \(F_L\) charts on the extra sites. At the incoming end use the longer prescribed state, at the outgoing end the longer chart with the shorter displacement. On the real corridor only the incoming extension is used. The defects touch only additional sites or joins and are bounded by \(10^{10}\Delta_n\) by Part 2 and the fast estimate. Thus \(G<10^{15}m^{5/2}\Delta_n\) since the weights are below \((3m)^{3/2}\). These are solutions on the same branches by the chart comparison and local uniqueness, with the identical logarithm. On the force ball the final time displacement and state at 100 cost below two. Cauchy on lines gives Lipschitz bound \(10^{20}\) for \(G\le10^{-19}\). Both changes cost less than \(10^{-120000-200n}\), using \(n^{5/2}\le10^{2n}\). Projection at height 68 costs at most \(e^{68\pi}<10^{94}\). The finite maps themselves need not be periodic.

## 4. The fold and identification

At zero mesh the state at 100 converges to the critical input. Compare with its degree-60 incoming expansion at site \(m\). The mismatch is \(O(m^{-20})\) by the uniform critical seed estimate in [Infinity100](Infinity100.md) and Part 2. In the forcing norm this tends to zero after one delayed block at the inlet. The same small-branch argument works throughout the translated spatial disk. Thus the zero-mesh error at 100 is bounded by summing the consecutive estimates. On \(|\epsilon|\le r_n\) add at most \(4r_n/\rho_m\) by Cauchy for mesh variation. This leaves error below \(10^{-30000}\).

From 100 to site one there are fewer than 100 regular solves. By Local112 Part 3 the current inverse costs at most \(2^{30}\), while the first two block derivatives cost at most \(2^{100}\). A frozen inverse on a state disk \(10^{-80}\) has contraction gain below one half for input changes at most \(10^{-140}\), and price below \(10^{45}\) per solve on state and rate perturbations. Allowing for the rate change and accumulating all steps costs at most \(10^{5000}\). Delayed functions therefore stay within \(10^{-24000}\) of the critical ones. For the stationary equations use the two-variable inverse \(2^{220}\) and the derivative and data bounds \(2^{300}\) on the quarter disks there. Input radius \(10^{-1000}\), unknown radius \(10^{-400}\) give a contraction below one half, a step at the center below \(10^{-800}\), and Lipschitz price \(10^{200}\). The partial center derivative holds the delayed input fixed. The finite positions have modulus below three and consecutive differences below \(10^{-110000-200n}\).

To identify the limiting coefficients, first fix any degree \(k\). Compare the long chart at an end with a *fixed* truncation at degree \(J\ge 2k+220\). On disks with radius proportional to \(1/m\) their difference is \(O_J(m^{-(J+1)/2})\), by summing from the first omitted majorant, also at translated outgoing time. Passage to retained coefficients on a weight half that disk radius costs a factor at most two. The incoming forcing and outgoing time inverse each cost \(O(m^{3/2})\). At a fixed analytic height above the critical threshold the growing high graph has the same comparison with this fixed truncation by [MultiAudit115 Part 3](MultiAudit115.md). Decrease the weight by a fixed factor for common disks. Removing it costs \(O_k(m^k)\), leaving vanishing discrepancy.

The preceding analytic construction works at each sufficiently high *fixed* height for all sufficiently large lengths. Indeed \(m\) then exceeds the height, the log estimate on the relative disk continues, and the sum of the weights times the defect is bounded by the same real-abscissa integral. Thus convergence is uniform on each compact substrip. On comparing two-site translates, differences from the two extra end steps tend to zero by the end residual and the geometric fast estimate. The limit of each fixed Taylor coefficient is periodic. Its harmonic moves down to height 68 by the rectangle identity on the periodic limit. For the real orbit take the subsequence \(n=2^a\) and \(J=2k+221\). In [InfinityCheck114 Parts 3–5](InfinityCheck114.md) start at a sufficiently large fixed regular index depending on \(J\), with \(p=(J-1)/2=k+110\). The cutoff error \(O(m^{-p+8})\) survives the \(O_k(m^k)\) cost of removing the weight. The growing chart differs from the fixed truncation at the inlet by \(O_J(m^{3/2-(J+1)/2})\) in the forcing norm. Continue through the fixed regular steps and simple fold. This identifies the limiting position coefficients on the real branch independently of the complex harmonic comparison. This reasoning uses constant-state uniqueness and then a triangular comparison at each fixed order, just as in MultiAudit115. It does not identify different truncations as functions at nonzero mesh.

## 5. Absolute bound on the physical jump

Form the two analytic amplitudes of [multi115](../computations/multi115.py), function combine, using the projected return and its conjugate-coefficient partner, and the regular position on each disk. The factors are given in Section 560 and Section 538, including \(h/\epsilon\) and the shifted reciprocal. Complex conjugation of coefficients is the holomorphic reflection \(f(z)\mapsto\overline{f(\bar z)}\). From Part 4, projected displacement below \(10^{94}\), position below three and elementary factors \( |h/\epsilon|<2,\ |1/\epsilon-1/h|<1,\ |\sigma|<2.01\), each amplitude costs below \(10^{300}\). The product rule gives successive differences below \(10^{-100000-200n}\) on the smaller disk. The coefficientwise limit is the actual amplitude in the moment formula. This only uses the finite-order version of the residue computation at each order.

Sum the Cauchy estimates, with the initial term at \(n=1\). Since \(x^j\le j!e^x\), the two amplitudes satisfy
\[
 \big|[\epsilon^j]J_{\pm A}\big|
 \le 10^{350}(10^{35001})^j j!.
\]
For the differentiated residual \(D_*\) in Section 566, take the oriented sum of the two jumps divided by \(2\pi i u^{10}\) as in Section 669. The conversion from Section 540 gives the Taylor coefficients of the real parity combination on the cut, after division by \(u^{10}\),
\[
 q_s=\frac{A^{11+s}h^*_{n,11+s}}{\pi(10+s)!},\quad s\ge0.
\]
Here \(n\) in the numerator denotes the desired coefficient parity. To check the convention, the slit integral of \(u^{10+s}\) gives \((10+s)!/(m)_{11+s}\) before division by \(b\). The geometric correction has no jump. These are the coefficients of the analytic germ by Sections 539–540, independent of how far the regular parts can be continued.

For \(j=s+11\) the two numerator bound, \(A<20\), and \(j\le2^j\) give
\[
 |q_s|\le 10^{350}(10^{35003})^{11+s}.
\]
In particular the logarithmic jump combination is analytic for \(|u|<10^{-35003}\). For real \(0\le u\le10^{-180000}\), write \(q=P_3+R\). The geometric series starting at \(s=4\) and its differentiated version give
\[
 |R(u)|\le2\cdot10^{526000}u^4,\qquad
 |R'(u)|\le 10^{526001}u^3.
\]
For this corollary one also needs the original regular banks. Their width \(2^{-235}\) exceeds the displayed small interval. This proof supplies no bound at \(u=.10\).
