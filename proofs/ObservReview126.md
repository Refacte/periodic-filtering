# Observations, sensitivity and ordered beta comparisons

[Readout proof](../paper/Read125.tex) · [Cut tests](../paper/Excursion125.tex) · [Numerical checks](../computations/obscheck126.py) · [Transcript](../computations/obscheck126.log)

Theorems 238–239 and 242–245 survive the following review under their recorded assumptions. Sections 3 and 4 below strengthen the sensitivity obstruction and the ordered-remainder tests. Neither settles the physical sign at 251. The exact stationary system, its specified writer and the comparison class with independent residuals have different information.

## 1. Read125.tex and NativeReview125.md

**Lines 4–18.** The position lattice pertains to the dyadic proposals. The true finite solution need not be on it. For any candidate position, changing one nonzero coordinate to a different 3910-bit proposal changes it by at least its local spacing, including crossing to a neighboring binade since the archived mantissas are strictly above the lowest mantissa. The one zero coordinate is identically real-axis constrained. The inverse multiplication by \(2z/h\) of the measured complex discrepancy costs less than
\[
 \frac{2(6.4)}6(1.42\cdot10^{-1186}+10^{-1190})<1.39\cdot10^{-1185}.
\]
This uses the direct forward test on the candidate. The bound does not follow from the padded radii alone. [Theorem 230](../paper/Decimal124.tex) needs the recorded successful writer model and the older physical premises throughout.

**Lines 19–29.** All arguments in the upper transfer fix the same proposed position and rate. Use \(j+32\) in the exponential and \(j-32\) in the denominator. The checker gives a second upper calculation by replacing \(E(t)\) with \(1+t/2+t^2/6+t^3/(24(1-t/5))\), since beyond degree three all successive ratios are at most \(t/5\). The position bound and the delayed argument comparison use independent radii .0205 and .024. For the current and delayed states keep the physical tube allowance and the chart tail. In [the native supplement](NativeReview125.md) the latter is below \(10^{-40}\), leaving room in \(4\cdot10^{-11}\) after the frame change. The rate cancellation is linear in the block perturbations *before* applying the perturbed inverse. Consequently one may average both blocks on the same segment then use the factored difference of [Section 626](../paper/Descent120.tex). Averaging pointwise transfer matrices would not give this formula.

**Lines 31–43.** The first row at degrees zero and one uses the frame identities. Tests that intervals merely contain these values would not prove exact vanishing. For orders two and higher the scaled absolute sum at .0205, including the degree-32 tail, bounds the quotient by \(|s|^2\) throughout the disk. The bound at zero follows by removability. The sign in the delayed transfer does not affect the majorant. The inverse perturbation multiplies the raw source by at most \(1.086/(1-.0002)<1.087\). Only an initial terminal error, once converted to moving coordinates, is injected at \(M\). The two-component recurrence with the new majorant for \(E\) gives \(v_J<293938,\ w_J<1057\). No global norm of a product of noncommuting matrices was inferred from their individual eigenvalues.

**Lines 48–65.** The constant finite frame is built after retaining the entire original time solve and rate computation. The linear coefficient of the ordinary preconditioner uses rescaling by 128 for held states and 32 for the rate. The upper bounds of the projected terminal and fold sums include their constant terms, so the positive powers may be priced at \(t\) times the difference between the total bound and a *lower* bound for the constant. For the linearization first use the coarse correction to put the segment inside \(6\cdot10^{-69}\). Substituting that radius in [Section 641](../paper/Transfer121.tex) gives a right-inverse defect below \(2\cdot10^{-42}\). With the row norm below \(78\cdot10^6\) the corresponding Neumann correction costs below \(2\cdot10^{-34}\). Include the projected product tail. The order \(B(I+(DB-I))^{-1}\) is necessary. The final sum in units of \(10^{-1120}\) is bounded by 6.328142 before rounding up to 6.33.

**Lines 66–80.** In [the calculation](../computations/native125.py) the Fourier index is \(k=n-1\). Use conjugate symmetry and negative phase in the forward average, then the factor \((-1)^k\) in the signed output. The held term has denominator \(2(n-\ell)\). The sample charge scales with \(\rho^{-k}\), while both alias and replacement estimates scale with \(4096^k\). The arithmetic keeps these separate. The existing [interval results](../computations/native125.log) enclose the readouts and all four differences with the two successive budgets. With \(Z_{247}>90.8171,\ Z_{248}>39.2714\), the independent checks in this edition use direct margins at every index through 599. The later estimate follows from \(C_m>.99\) and growth of \(\phi_m/m\). A sequence first failing at step \(j\) has negative parts costing at least the needed drop in 1-norm, hence at least the drop divided by \(\sqrt j\) in 2-norm. The two sufficient bounds include equality because the verified margins exceed the listed thresholds strictly.

**Lines 85–102.** Theorem 239 varies the raw equations with independent signs. They are not sign-correlated arithmetic perturbations. The normalized upper forcing on the full disk is less than \(10^{-733}\), and the terminal discrepancy is zero. The [Section 627](../paper/Descent120.tex) continuation thus costs below \(6\cdot10^{-718}\). The lower equations change only through the terminal input and the direct fold term. Cauchy on the position half-disk gives negligible change in the derivative. Reality follows from uniqueness under reflection. The equations agree through 249. At order 250 only the derivative of the unperturbed equations at mesh zero and the applied forcing at 250 survive subtraction. In particular, this is an exact sensitivity identity for the Taylor slot.

**Lines 104–124.** The fold response uses half of the first entry in the first row of the fold inverse. Its lower estimate follows from the constant calculation, including the inverse correction. At \(J\) the bound uses the whole terminal row followed by the constant-to-moving frame conversion. Then transport towards increasing \(j\) by multiplication of a *row* on the right by \(-T_j\). The raw force at the current site is acted on before this multiplication. The slow-coordinate lower bound uses \(1/(j+32)\) in the positive term and the fast-coupling debit uses \(1/(j-32)\) in the ratio numerator. The exact error bounds of [the native supplement](NativeReview125.md) leave the slow inverse-row norm above 1.02 and the fast one below .56. A second calculation here rounds the ratio up and the gain and accumulated mass down on a fixed grid of spacing \(10^{-36}\) at every site. It gives a sum above 15626115715. Signs of the real inputs may be chosen independently on the two raw components. At \(n=251\) the denominator \(247!\) follows from \(n-4\). For \(u_{249}\), the lower slot is unchanged. These checks confirm both claimed displacements.

## 2. Excursion125.tex and RadiusReview125.md, Parts 4–6

**Lines 4–28.** Interpret \(q\) as the normalized oriented *sum* on each parity, and \(h_m\) as the real Fourier coefficient at the circle prior to radial scaling and division by \(b\). The factor \(p_m\) is required in the identity. It may be dropped only in the estimate of a nonnegative loss. Write \(x=1/11\) and \(s=u/(1+u)\). With \(\nu_m\) the conditional law in Section 712 and \(M_{m,d}=\mathbb E_m t^d\), the incomplete beta formula gives
\[
 U_{m,d}:=p_mM_{m,d}
 =10^d\frac{(10+d)!}{10!(m-11)_d}
 \left(1-\sum_{k=0}^{10+d}\binom mk x^k(1-x)^{m-k}\right).
\]
Use falling factorials and \(m>10+d\). This follows by differentiating the binomial tail and checking its value at zero. The checker uses this expression instead of expanding the change of variables of [radius125.py](../computations/radius125.py). The conditional tilt is decreasing for all later indices, including a single-step shift, so the bound at 249 serves both parities with their respective envelopes. A possibly unbounded increasing envelope can first be truncated and then recovered by monotone convergence. The angular charge decreases as \((m+1)/((m-10)\rho)<1\). The margin increases on each parity by the positive polynomial terms and decrease of the weighted geometric charge. The sum \(1481.515+S_0(2.737\cdot10^{30})<3117\) passes while replacing 1481.515 by 1482 fails.

**Lines 30–36.** Holomorphic reflection symmetrization preserves the disk norm bound and the real parts of the Taylor coefficients. At \(c=1\) the maximum principle gives the constant. For \(0\le c<1\), Schwarz's lemma applies after the disk automorphism. Division by the variable then leaves a disk map. Formal expansion using \(1-c^2-c(f-c)\) proves the first \(d-1\) signs, because only the original coefficients through \(d-1\) enter. On the real interval the difference \(f(t)-tg(t)\) equals \(c(1-(tg(t))^2)/(1+ctg(t))\). Apply the result to the parity sum divided by the asserted cap. Individual endpoint caps of that size would not by themselves be a cap for their sum.

In the supplementary lower-real-part variant the Poisson kernel minorant has Fourier coefficients \(\{v^k-v^{2d-k}\}/(1+v^d)^2\) for \(0\le k<d\), obtained from the two shifts by \(d\). Higher coefficients cancel. The constant coefficient equals \((1-v^d)/(1+v^d)\). The two-sheet variant requires both continued values on the same circle after subtraction of the same polynomial. Their differences each cost at most \(2E\) and the two endpoints together cost \(4E\) before division by \(2\pi r^{10}\). The upper arc alone does not provide this bound.

**Lines 41–80.** For 243 the stated iterated almost-everywhere hypothesis suffices directly, without a product-measure argument. Integrate first in \(y\), then \(x\), and divide by \(D>0\). Integrability for the common measure suffices even if that measure is infinite. The signed order used in the application requires the earlier excess to be \(p\). For 244, \(x>0\) almost everywhere permits division. Both integrals on the right are finite, and \(ab>0\) keeps the left strictly positive after integration. These match the statements in [Cross125](../lean/Cross125.lean) and [Secant125](../lean/Secant125.lean).

**Lines 85–119.** The mean of \(g=t^4(1-t)/(1+t)\) lies strictly between zero and its single interior maximum because the conditional law has strictly positive density throughout the interval. Thus the two roots of the centered function are distinct. The lower comparison via the crossing in Section 714 retains the negative part of the signed measure, using \((1-t)^2/(1+t)\le1\). The direct recurrence in Part 4 below independently verifies both initial strict gaps without locating the crossing. The tilted laws differ by a positive constant times \(x=(1+.10t)^{-2}\). Applying Theorem 244 to the centered function gives the sign at the next pair with the normalization included.

**Lines 124–158.** The signed measure \(g(\mathrm d\nu_i-\mathrm d\nu_m)\) is negative then positive and has positive total mass. The product with the nondecreasing multiplier is integrable because the potentially singular factor cancels in \(gh\). For the stated unnormalized comparison the multiplier's nonnegativity is needed. Bessel applies to two distinct angular modes, both above the degree of the subtracted polynomial. Keep the change-of-mass term in the adjacent difference and start induction separately from 247 and 248. Direct comparisons through 599 give the stated strict allowances. For the last assertion the ratio of the Poisson kernels at the later and earlier abscissae is increasing in \(\cos\theta\), hence minimized at \(\pi\). Harmonic boundedness above suffices for the order assumption. Integrability of \(f\) under the conditional laws remains a separate requirement.

## 3. A sensitivity obstruction even with 419 exact small-circle nodes

**Proposition.** Retain the finite sensitivity class of Theorem 239, allowing only an analytic perturbation of the *first* raw fold row. Require the Section 650 disk bound, preserve every jet through order 249, and even keep the complete unperturbed finite solutions fixed at all four large-circle sites of Section 648 and at 419 of the 429 small-circle sites, including the four narrow repeats and their conjugates. There are such perturbations in both directions shifting the signed order-251 readout by more than 38.26 and \(u_{249}\) by more than 4297, with the other contributions held fixed.

**Proof.** Set \(R=2^{-12},\ \rho=6381510/10^{12},\ w=\epsilon/\rho,\ v=\epsilon/.00015\). Use the two opposite perturbations
\[
 \pm\frac{10^{-1120}}{85}w^{250}(1-w)
 \left(\sum_{j=0}^{38}w^{11j}\right)
 (1-v^2)(1-2v\cos(\pi/8)+v^2).
\]
The large sites are \(\pm1,\exp(\pm i\pi/8)\) in \(v\). At a small site with index \(k\), the geometric sum vanishes unless \(k\) is a multiple of 39. Of those eleven exceptions the real positive site is also a zero. Thus the ten remaining indices are \(39,78,\ldots,390\), disjoint from the repeated sites \(0,53,107,214\) and their reflections. At every zero the finite equations are unchanged, so local uniqueness fixes the complete solution.

Write \(L(t)=(1+t^2)(1+2t\cos(\pi/8)+t^2)\). On the small circle the charge in units of the raw tolerance is at most \(78L(\rho/.00015)/85<.994\). On the full disk put \(T=R/\rho\). The geometric sum ends at exponent 418. Therefore the charge is at most
\[
 10^{-1120}T^{669}(1+1/T)\frac{25}{85(1-T^{-11})}
 <2.1\cdot10^{-62}
\]
since \(L(R/.00015)<25\). The frozen inverse of Section 641 gives an additional initial step below \(1.5\cdot10^{10}(2.1\cdot10^{-62})\), with unchanged contraction bound because the forcing is independent of the unknowns. Thus the perturbed branch exists on the entire disk, is real under reflection and stays in the correction ball. Treating this branch as a candidate in the original equations, the stripped displacement costs less than \(13(2.1\cdot10^{-62})\) by Section 641. Combined with \(1.81\cdot10^{-55}\) from Section 650 this stays below the cap \(2\cdot10^{-55}\).

At order 250 the extra factors all have constant coefficient one. The first fold response exceeds 3.938 in absolute value by Theorem 239. The resulting shift exceeds
\[
 \frac{3.938\cdot10^{-1120}}{85}\,
 \frac{(2\pi^2/\rho)^{250}}{247!\,226\cdot227\,b}>38.26 .
\]
Multiply by \(\phi_{249}226\cdot227/(249\cdot248)\) for the stated difference. The order-249 and lower jets have not changed. This proves the proposition.

This construction matches the **exact unperturbed** branch at the specified sites. It yields a lower bound on a uniform uncertainty radius when the remaining sites allow independent residuals. It does not assert that the original dyadic proposals are themselves two solutions or that the actual unknown central coefficient has magnitude below 38.26. The ten exceptional sites are chosen, not arbitrary. A verified bound for their true roundoff, as opposed to a tolerance check, would supply additional information.

## 4. Normalize by the comparison density for a stronger ordered test

Use the hypotheses of Section 714 including the physical jet enclosures of [the coefficient run](../computations/coeff125.log). In this part \(\rho=1.10\), \(U_{m,d}=p_m M_{m,d}\) as in Part 2, and \(E\) denotes the Section 714 angular norm. Set
\[
 g=t^4(1-t)/(1+t),\qquad H=(B-f)(1+t)/(1-t),
 \qquad G_m=p_m\mathbb E_m g .
\]
On each parity define
\[
 a_m=S_0\left(\sum_{d=0}^3 c_d U_{m,d}+B U_{m,4}\right),\qquad
 s_m=S_0 p_m\mathbb E_m(gH).
\]
Then \(Z_m=a_m-s_m+\eta_m h_m\). Here \(h_m\) is the actual real angular coefficient. Keep integrability of \(f\).

**Improved sign test.** It suffices that \(H\) be nondecreasing. It may take negative values. Each row implies onset at 230 under the continuation, angular and observation hypotheses.

| Upper limit on \(E/10^{21}\) | Use \(B/10^{32}\) | Binding checked index |
|---:|---:|---:|
| 0 | 11.02 | 271 |
| .5 | 9.58 | 267 |
| 1 | 7.74 | 261 |
| 1.2 | 6.68 | 257 |
| 1.3 | 5.72 | 251 |
| 1.4 | 2.30 | 249 |

Indeed, after weighting by \(g\) and dividing by its mass, the likelihood ratio of the later law to the earlier one remains a positive constant times the decreasing function \((1+.10t)^{-(m-i)}\). The crossing argument, now with **zero** total signed mass, gives \(s_m/G_m\le s_i/G_i\) for \(m>i\) on the same parity. Equivalently average the increasing \(H\) under the two weighted probability measures. This comparison uses neither a sign assumption on \(H\) nor the secant lemma. It is sharp for constant \(H\).

For \(m\ge249\) take the matching \(i=247,248\), \(\lambda=G_m/G_i\), and \(z_{247}=90.8171,\ z_{248}=45.1246\) from Theorem 238. It suffices by Bessel that
\[
 \phi_m C_m+\lambda z_i+a_m-\lambda a_i>
        E\sqrt{\eta_m^2+\lambda^2\eta_i^2}.
\]
The coefficient of \(B\) on the left is strictly negative since \(U_{m,4}/G_m\) is the expectation of the increasing function \((1+t)/(1-t)\) under the weighted law. Test through 599. At angular budget \(10^{21}\) the limiting allowance at 261 exceeds \(7.76002\cdot10^{32}\). From 600 onwards, \(G_m\le U_{m,4}<.00205\) and \(G_i>.018\) give \(\lambda<1\). Discard \(a_m\) and \(\lambda z_i\), both positive, and use
\[
 .99\phi_{600}>1.4(1640+1)+S_0(4\cdot10^{29}+.077\cdot11.02\cdot10^{32}).
\]
These estimates prove all six rows.

**Sharper physical difference test.** Suppose in addition \(H\ge0\). Each of the following pairs suffices for \(u_m\ge-407\) at every \(m\ge245\).

| Upper limit on \(E/10^{21}\) | Use \(B/10^{32}\) | Largest checked cost at |
|---:|---:|---:|
| 0 | 6.48 | 249 |
| .10 | 2.99 | 249 |
| .15 | 1.24 | 249 |

For \(249\le m<600\) let \(i=m-2\), and now call the matching 247 or 248 anchor \(j\). The relevant comparison is
\[
 s_i-s_m\ \ge D\,s_j,\qquad
 D=\min\left\{\frac{G_i-G_m}{G_j},
               \frac{\eta_i-\eta_m}{\eta_j}\right\}>0 .
\]
To see it, write the left side as the integral of \(H\) times the common measure \(S_0p_jg\,\mathrm d\nu_j\) times
\[
 R(x)=\frac{\phi_i}{\phi_j}x^{(i-j)/2}
       -\frac{\phi_m}{\phi_j}x^{(i-j)/2+1},\qquad
 x=(1+.10t)^{-2}.
\]
As a function of \(t\), \(R\) is increasing then possibly decreasing. This follows from the single possible critical point of \(x^k(a-bx)\) with \(a,b>0\) and \(k\ge0\). At \(t=0\) the value is negative, and at \(t=1\) the value is the second entry in the minimum. Its mean under the normalized common measure is the first entry. Hence \(R-D\) changes sign from negative to positive once in the interior, has nonnegative integral, and stays nonnegative up to the final endpoint. Comparing \(H\) to its value at the crossing proves the bound. The minimum cannot be increased for the full cone of nonnegative nondecreasing multipliers. Constants realize the mean, and indicators of ever shorter terminal intervals approach the endpoint value.

Using \(Z_{247}<90.826,\ Z_{248}<135.494\), write these upper bounds as \(z_j^+\). Substitute for \(s_j\) and apply Bessel to obtain
\[
 -u_m\le a_i-a_m-D(a_j-z_j^+)
  +E\sqrt{\eta_i^2+\eta_m^2+D^2\eta_j^2-2\mathbf 1_{i=j}D\eta_i^2}.
\]
It is essential to combine the coincident angular modes at the first step. The checker verifies the three costs are strictly below 407 through 599.

At \(m\ge600\) revert to the normalized comparison of Section 715 with the induction there. The previous-state and angular terms together are below one, as in [the earlier supplement](RadiusReview125.md). For the rest the ratio of the two conditional densities is at least \(\rho^{-2}\), since the extra normalizer divides by the expectation of \(x\le1\). Thus \(\Delta_d\le(1-\rho^{-2})M_{i,d}\). The remaining cost is less than
\[
 S_0(1-\rho^{-2})\left(1.235\cdot10^{29}+.00205\cdot6.48\cdot10^{32}\right)<406.
\]
Theorem 238 supplies the first four steps.

**How the masses are verified.** The checker uses the binomial beta formula of Part 2 for \(U\), with no imports from the paper's computational modules. Put \(s=u/(1+u)\), \(x_*=1/11\), \(C=(m)_{11}/10!\), and define
\[
 I_m=\int_0^{x_*}s^{14}(1-s)^{m-15}\,\mathrm ds=U_{m,4}/(10^4 C),\qquad
 J_m=\int_0^{x_*}\frac{s^{14}(1-s)^{m-15}}{1+9s}\,\mathrm ds.
\]
Since \((1-t)/(1+t)=(1-11s)/(1+9s)\),
\[
 J_{m+1}=(10J_m-I_m)/9,\qquad G_m=10^4 C(20J_m-11I_m)/9 .
\]
At \(m=15\) start with \(\log(1+9x_*)/9\), then replace the running value by \((x_*^k/k-\text{value})/9\) for \(k=1,\ldots,14\). Each update raises the numerator exponent by one. The calculations use ball arithmetic at 170 decimal digits for the mass recurrence. The values of \(c_d\) are enclosed using the full outputs of [coeff125](../computations/coeff125.log), with both parities included. The direct and difference tests keep all four intervals. The script verifies the scalar inequalities under the assumptions only. It does not verify the actual continuation or the ordered multiplier hypothesis.

Run `python -B obscheck126.py` in the [computations directory](../computations/README.md) with python-flint and assertions enabled.
