# Checking the stationary grid and the first unresolved order

[Proof under review](../paper/Refined131.tex) · [Analytic comparison](Alias130.md) · [New independent computations](../computations/review132.py) · [Transcript](../computations/review132.log)

I found no counterexample to Theorems 321–323 under their stated analytic, physical and validated-execution hypotheses. All three use the same selected branches. The numerical proof of 323 needs every pointwise guard and the interval arithmetic behind the recorded runs. I rechecked the records and the extraction. I did not generate another set of 215 trajectories for this review.

## Theorem 321

**Lines 4–13.** Read the replacement in the variable \(w=4096z\). The bound to substitute from [Section 788](../paper/Return129.tex) is \(18(88008)\eta_k/.81\), with
\[
 \eta_k=(21000/2450)^{k+5}(42000)
       \left(\frac{1.155}{.02768\sqrt{21000}}\right)^{2002}.
\]
Take one output coefficient at a time. The finite stationary solve still requires the norm of the entire jet. The chart used to initiate the actual finite calculation at \(M\) is unchanged.

**Lines 15–34.** The degree-2001 calculation with the original 45 low slots gives .1535967592 to ten digits. This bounds the chart on the spatial disk .0277 with the independent mesh bound .0028. Sum the mesh coefficients only at \(x=2450/(4096M)\) or smaller. The two shift inequalities bound displacement and Lipschitz constant on the ball of radius .001 about one. Thus the two input radii there are at most .02768 and \(.02768/\sqrt{.999}<.0277\). The resulting norm is below .16. The normalized hyperbolic rows satisfy the bound 100 on this residual disk as in [Orbit118](Orbit118.md), allowing .22 on the two state components. The zero spatial jet comes from the exact regular equations. For algebra-valued inputs the remaining scalar spatial series needs the geometric factor \(1/(1-.30)\). The single-value maximum principle used later on the alias disks would not by itself justify dropping this factor here.

**Lines 36–43.** With \(ja_j<.6\), define \(A_0=5(1.187)^2+1.1(1.8+.01)\) and \(C_0=1.1(16.8+.04)\). The excess times \(j\) is at most \((A_0+C_0)/(1-C_0/2450)<27.76981\). The partial derivative tests are used on the original moving arguments below .024, never on .02768. The state and delayed frame comparisons are uniform on the intervening tube.

**Lines 48–61.** For the original \(j^{-320}\) tube the relative transfer is at most \(1/(1+13/j)\). For the new \(2j q_j\) barrier, \(q_j=(1.155/(.02768\sqrt j))^{2002}\), it is at most \(1/(1+693/j)\). Indeed \(1000-k\ge721\) and
\[
 (1+1/j)^{721}\ge(1+28/j)(1+693/j)
\]
by Bernoulli on each factor separately. Thus the first barrier frees \(10/j\) from \(J\), and the new one frees \(600/j\) from \(M\). The latter pays \(1200q_j>200q_j/.70\). The homogeneous contribution from infinity vanishes at fixed \(M\) since \(k+28-320\le-13\). In the independent identification with the selected jets, \(k+1\le280<312=320-8\) suffices. On the common interval the signed comparison in Section 678 gives \(1+5/j\), hence the power \(k+5\). Use the whole-jet cost \(2(k+1)(1.5\cdot10^{10})/.81\) to justify the solution ball, and the one-coefficient argument from Section 789 only at the end. The replacement charges in units of \(X\) at \(k=277,278,279\) are below \(1.17\cdot10^{-14},2.95\cdot10^{-11},7.41\cdot10^{-8}\), respectively.

## Theorem 322

**Lines 63–84.** In [Alias130](Alias130.md) the letter \(N\) denotes the paper's \(L=18000\). The three stationary maps use the same held position and solve the fold at each mesh. Their decomposition is \(P_M=P_J+(P_L-P_J)+(P_M-P_L)\) as germs at zero. The radius assigned to a difference requires both functions there. The large disk is required for \(P_J\) alone.

**Lines 89–112.** The logarithm is continued initially from zero, using \(t<2\pi\) and the sine product after removing \(\log j\). The displacement and its derivative are bounded on the full disk about \(j\) before replacing \(j-32\) by a better lower bound for \(|v|\). For \(\zeta=hv\) and \(|\Im\zeta|\le\pi\), use the denominator estimate at the actual radius \(|\zeta|\) in Section 676. The result \(|h|/(1-e^{-|h||v|})\) increases in \(|h|\) and decreases in \(|v|\), with limit \(1/|v|\) at zero. On the middle disk's second arc the minimum over real parts is at least one until the cosine becomes positive, and then at least \(-\sin t_L\). On the small disk, when \(u=|\Re\zeta|\ge2\), the upper imaginary endpoint is below \(3\pi/2\). For a bin \(p\le u\le p+.05\) with \(u\le2\), the actual cosine is bounded above by \(c_p=\cos\sqrt{t_M^2-p^2}\). The convex quadratic in \(q\) attains its minimum at \(\max(c_p,e^{-(p+.05)})\). The 40 tests pass. The \(j+10\) improvement is used only on the middle disk through site 3000.

**Lines 114–123.** The middle and small arguments stay below .02395 and .0236. The shift bound uses .02397, and the delayed argument is below .024. In the second shift comparison use \(13/J^2\) rather than the older \(12/J^2\). The six derivative checks at rate increment .00037 suffice by inclusion. In each interval \([j,k)\) bound every transfer factor by its value at the left endpoint of the majorant. The breakpoint 3000 matters because of the change in the lower time bound. The products are below \(7.01\cdot10^{11}\) and \(1.384\cdot10^9\).

**Lines 128–150.** In the middle problem the scalar mesh is fixed. Divide the residual by the vanishing spatial power before applying the scalar maximum principle. For a charge within a partition interval, use the product updated through its right edge, since every bound is greater than one. This controls every suffix transport within the interval of the descent and hence the continuation tube as well. The factor six is two for the current inverse and three for the physical frame, giving \(H<2.352\cdot10^{-125}\). On the small disk the chart switch occurs at \(M\) only. Split the spatial powers at 642 and 952. The new ordinary forces occur only on \(L\le j<M\), because below \(L\) the two exact returns solve common equations at a common position. The factor nine pays both conversions at \(J\). Using the unrounded product gives a discrepancy below \(6.263\cdot10^{-192}\) in the constant frame.

**Lines 152–165.** The largest disk has no upper regular step. Using a transfer derivative at .0252 would exceed the .024 comparison disk. The chart evaluation and the held-reference comparison instead use .040. The interpolation in the mesh is on the identical low polynomials, with the three larger reference radii used only for the specified tails. The .001 rate disk is admissible, and Section 643 gives the preconditioned bound \(3000(2)(6)e^{3.2}<10^6\). The defects at radii 1.51 and 1.22 are below \(4.84\cdot10^{-6}\) and \(2.25\cdot10^{-10}\), respectively. The projected inverse uses the right defect after applying the output row. Pay the extra 80000 on the large disk. The factor 8 is justified only on the smaller disks. Substituting the shorter root into the longer system leaves just the common-position terminal discrepancy. This gives the prices below \(6.54\cdot10^{-49},6.21\cdot10^{-120},5.52\cdot10^{-187}\).

**Lines 167–170.** With \(a=4096\rho\) and \(n=429\), each cap \(U\) on radius \(g\) contributes \(U/(g^k((g/a)^n-1))\) to the error in the coefficient of \(w^k\). Multiply by \(4096^k f_k\) as in Section 793. The total at 277 is \(1.439466414\cdot10^{-59}\) to ten digits. At 278 use the formula again, not the rounded bound for 277. The price there is below \(2.81\cdot10^{-57}\). No infinite replacement is included in these alias bounds.

## Theorem 323

**Lines 175–192.** In [refine130.py](../computations/refine130.py) the first stored dyadic is checked against the older proposals. The second is the actual new position. In the proof pass [fast122.py](../computations/fast122.py) recomputes the terminal state at that position, sets the top to its midpoint, then computes exactly 20,999 ordinary pairs and the separate fold pair. There is no residual at an additional ordinary site \(M\). The nonreal time box has radius \(2\cdot10^{-1240}\) on both real components, with the real case using the real interval. A derivative gain below .001 turns the time residual into a root distance below the component radius. The full chart image before recentering gives \(T_i\). A ledger retaining only its midpoint would be insufficient. The large-site guard changes precision temporarily, restored before each next step and before the fold. At \(J\) both guards apply. The collecting replacement for the norm in the sweep does not intercept calls internal to the other modules. The final assertion on the length would also detect an extra evaluation in that pass.

The raw bounds \(R_i,T_i,F_i\) must pass before averaging. The ledger and independent decimal reconstruction give respective maxima below \(3.93\cdot10^{-1246},2.745\cdot10^{-1240},1.46\cdot10^{-1245}\). With \(U_i=294000R_i+143T_i\), the Section 762 projected cost is covered by
\[
 E_i=23900000000R_i+11500000T_i+4F_i.
\]
The regular and fold rows entered as complex moduli. Round the printed upper endpoints with their radii included. The full mean counts index zero once and every other independent index twice. This gives \(\bar E<9.10\cdot10^{-1235}\). The script [witness131.py](../computations/witness131.py) checks the raw inputs independently of the rational decoding. The older Lean integer decision in [Measured131](../lean/arithmetic131/Measured131.lean) tests only the weaker mean \(5\cdot10^{-1234}\) and the coarser product allowance .46. The sharper mean follows from the numerical ledger calculation.

**Lines 194–203.** Subtract the whole held polynomial at the nodes, transform the resulting correction, and restore the exact Taylor convolution. The checker [review132.py](../computations/review132.py) repeats this path using \(\exp(2\pi i j/429)\) and the exact recovered dyadics. The readout uses the negative Fourier phase, the sign \((-1)^k\) on the position term and the analytic addition outside that sign. In the direct full-position path charge the held tail \(4096^{62}\rho^{429}/(1-\rho^{429})\). The factor on the raw mean is \(f_k/\rho^k\), where \(f_k=A^k/((k-3)!\,226\cdot227 b)\). At \(k=277\) the measured cost is below .074544. The charges at \(k=278\) are analyzed below.

**Lines 204–216.** In the rounded table take the lower bound for \(X_{k+1}\), the upper bound for \(X_{k-1}\) and \(c\le1.000001\), with \(c\) constant on each parity. The quantity before division by \(c\) is positive at every site. The smallest guaranteed margin from the rounded integers alone occurs at \(k=277\) and equals
\[
 \frac{18188222139844}{22079079079057}>.8237763 .
\]
This independently strengthens the strict comparison .8237. The two real interval hypotheses and the reserve bound used by [Readings131](../lean/endpoints131/Readings131.lean) are inputs to its zero-debit implication. The six new comparisons consume none of the available budget. There are still 266 entries in the first block after them.

## Why the current signs stop where they do

At order 279 the independent calculation gives the following price decomposition.

| Source | Allowance in \(X_{279}\) units |
|---|---:|
| Regular residuals | 46.6249609874 |
| Terminal state | 791.840435326 |
| Fold | below \(1.56\cdot10^{-8}\) |
| Infinite replacement | below \(2.95\cdot10^{-11}\) |
| Alias | below \(2.81\cdot10^{-57}\) |

Both leading charges individually exceed the measured center \(23.1439469574\). An improved terminal enclosure by itself is therefore insufficient with the old regular prices.

### A single varying coefficient in the recorded-disk class

Use the class of Section 844 with the three radii and caps of Theorem 322 and the new dyadics. Let \(C\) interpolate the held-subtracted values at \(w=a\omega^i\) in degree below 429. Its absolute coefficient sum at 1.51 is below \(2.215\cdot10^{-80}\). Consider
\[
 C(w)\ \pm\ 2.65\cdot10^{-1236}(w/a)^{278}.
\]
The change costs below \(1.5\cdot10^{-746}\) at 1.51. Assign the entire function to the first summand and zero to the other two. At each observation the modulus of the change is less than \(23900000000R_i\), even when the other two allowances are removed. All other Taylor slots agree exactly with those of \(C\). Keeping the analytic addition fixed, the change in \(X_{279}\) exceeds 24.44303 in either direction. Thus the two signs are both possible in this class. The adverse choice has centered debit above 1400 already at \(k=278\). This example fixes all other coefficients to the interpolant values. There is no assertion that these equal the unknown exact physical coefficients.

### Perturbing only the upper equations

A separate comparison uses the actual finite equations with additive errors in their upper ordinary rows. Keep the terminal and fold equations exact. Allow raw component errors at the observation nodes up to the recorded regular bounds \(R_i\), reflected to the whole circle. The centers of the new solutions may move. There is no claim that they reproduce the old proposed positions.

Let \(D\) interpolate \(R_i\) at the 429th roots of unity in degree below 429. Conjugation gives real coefficients. Its constant term is the mean \(\bar R\), and every coefficient costs at most \(\bar R\). For each raw component of each upper row choose a real sign and add
\[
 \pm (z/\rho)^{278}D(z/\rho).
\]
On \(|z|\le1/4096\) this costs at most \(429\bar R a^{-706}<10^{-125}\). Pay two for normalization. For fixed position Section 627 gives physical motion below \(3(4.68\cdot10^{10})(4+2(18550))2\cdot10^{-125}<1.1\cdot10^{-109}\) in the upper system. This applies uniformly on the .001 position ball about the held solution. Multiply by three in the terminal row and by \(2/.001\) for the derivative on the inner half-ball. The contraction and invertibility tests of Section 641 remain strict. Thus the changed holomorphic solutions exist, with real Taylor coefficients by conjugation and uniqueness.

All coefficients through degree 277 remain unchanged by recursive uniqueness. The change in degree 278 is exactly the constant inverse response to the leading vector. Choose the signs separately to align the entries of the stripped row of Section 707. The same lower sum \(1.56261\cdot10^{10}\) applies, since the unperturbed Jacobian at zero is independent of the order of the first new term. Reversing all the signs gives the opposite displacement. In \(X_{279}\) units its magnitude exceeds
\[
 (f_{278}/\rho^{278})\,\bar R\,(1.56261\cdot10^{10})>30.48 .
\]
Within polynomials of degree below 429 after removal of the 278th power, taking the constant term as the discrete mean also proves optimality of \(\bar R\) for the individual leading entries. This does not assert that the displayed lower bound on the inverse norm is optimal.

For a perturbation with more decay on the larger disk use the degree-214 integer polynomial `poly` in [review132.py](../computations/review132.py) multiplied by \(10^{-1252}\) in place of \(D\). The integer coefficients were found by alternating a projection on the nodal disks and a projection on degree and constant term, followed by rounding. Only the final integer witness matters. Its constant term after scaling is \(1.95\cdot10^{-1246}\), and every node uses less than .986 of its own regular allowance by direct outward Horner evaluation. The sum of absolute integer coefficients is 8332460. Even at \(1.22/4096\) the raw forcing costs below \(10^{-423}\). For the shortened problem at \(L\) restrict the change to the common rows. At \(J\) there is no changed row. On the respective disks of the two longer problems the same continuation estimate, using the larger product \(7.01\cdot10^{11}\), gives upper motion below \(2\cdot10^{-406}\). The additional terminal residual costs at most three times that amount. Cauchy on the inner position ball and the previous inverse argument then leave the original three caps valid, using the unrounded strict margins in the proof of 322. The opposite leading displacements exceed 28.10 in \(X_{279}\) units.

These are lower bounds on sensitivity to **permitted changes of equations**. No perturbation is allowed when proving a sign of the true physical series. In particular the displacement from an unknown exact value does not by itself locate that value or show that the perturbed readouts have opposite signs.

## A signed a posteriori bound from the stationary equations

At each node use the coordinates, equations and normalized upper rows of [Sections 655–657](../paper/Lift122.tex). Write \(X\) for the full proposed tuple, \(X_*\) for the exact finite solution, \(D=DU(X)\), and \(d=\|U(X)\|_\infty\). The local comparison requires the segment in the \(10^{-37}\) ball about \(X_*\). Under the pointwise assumptions of 323 this follows first from the much coarser Section 627 continuation at fixed position, the Section 641 inverse in the lower equations, and the .108 upper position derivative. The guard identifies the proposal with the continuation of the perturbed branch. Merely checking a small numerical norm away from this branch would be insufficient.

For \(K=3.1\cdot10^{18}\), \(L_2=3.1\cdot10^{21}\), the inverse bounds of Section 657 imply
\[
 \|X-X_*\|\le Kd+\tfrac12 L_2\|X-X_*\|^2\le 2Kd .
\]
The last bound follows by absorption on this segment. In the Taylor remainder use \(D^{-1}D^2U\) evaluated with the inverse at \(X\) and the second differential along the segment. The uniform bounds after \(D_*^{-1}\) in Section 656 and the inverse perturbation in 657 apply to this mixed evaluation as well. The ledger gives \(d<3\cdot10^{-1240}\) after normalizing the second upper row, since the largest charge is in the physical terminal coordinates. Hence \(2Kd<2\cdot10^{-1221}\).

Let \(\ell\) read off the stripped position change, so \(\|\ell\|_1<.501\), and let \(p\) be any complex row, using the complex linear pairing. With \(\delta=\|\ell-pD\|_1\),
\[
 |\ell(X_*-X)+pU(X)|
 \le \delta Kd+\tfrac12\|\ell\|_1 L_2(2Kd)^2 .
\]
Indeed replace \(X_*-X\) by \(-D^{-1}U(X)\) with the preceding quadratic remainder, then pair the linear term with \(\ell-pD\). The second term costs below \(3\cdot10^{-2421}\). Thus a verified adjoint defect \(10^{-18}\) leaves a price below .008579 at order 279. A defect \(10^{-22}\) leaves below .009614 at 280. These are the remainder charges alone. The signed products \(-pU(X)\) must themselves be computed and enclosed, including the true terminal residual. The stored three maxima per node are insufficient for this step.

### An estimate across a whole parity band

Write \(\varepsilon_i\) for the error remaining after the signed correction at node \(i\), inclusive of errors in evaluating that product. Let \(\widehat\varepsilon_j\) use the Fourier convention with division by the number of samples \(n\). For one parity set
\[
 \gamma_k=\frac{(A/\rho)^k}{b c(k-1)!},\qquad
 s_k=(1-r_k^2)^{-1/2}.
\]
On any subset of one parity between 252 and \(l<n\), the normalized error of a centered difference from this source is
\[
 s_k(-1)^k(\gamma_k\widehat\varepsilon_k-r_k\gamma_{k-2}\widehat\varepsilon_{k-2}).
\]
Put \(q=(\rho/A)^2(l-1)(l-2)<1\). Each \(\gamma_{k-2}/\gamma_k\le q\), and \(s_k\) increases here. The squared Frobenius norm of the two-entry row matrix is at most \(s_l^2\gamma_l^2(1+q^2)/(1-q^2)\) by a geometric sum of squares. Parseval therefore bounds the Euclidean norm of these errors by
\[
 s_l\gamma_l \sqrt{\frac{1+q^2}{1-q^2}}
 \left(\frac{1}{n}\sum_i|\varepsilon_i|^2\right)^{1/2}.
\]
Alternatively each Fourier component costs at most the mean absolute error, giving the factor \((1+q)/\sqrt{1-q^2}\) times that mean. For \(\rho\le A/(2l)\) the first factor is at most \(\sqrt{17/15}\), uniformly in the band length. At the present radius through \(l=279\) it is below \(1+10^{-16}\). Taking negative parts is nonexpansive, so the estimate adds to the square root of the computed budget. Independent replacement, alias and analytical uncertainties must also be added. This controls the loss from a residual certificate. It supplies no estimate on the signed physical center for unmeasured blocks.
