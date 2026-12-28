# Adverse moments and primitive jumps

This review records the estimates available at stage 126. See the [proof guide](README.md) and [latest finite comparison](Progress132.md) for subsequent results.

**Permanent onset is still 230 or at least 252.** Under the inherited physical assumptions and successful writer model, the signed coefficients are negative from 3 to 229, then positive through 250. Order 251 is unresolved. Without that writer premise use the older interval result through 247, giving 230 or at least 249. Eventual positivity starts at a theoretical index far beyond this range. No claim here bridges that interval unconditionally.

The main new result for this question is the nearly sharp comparison in **Theorems 257 and 258, pages 742–746**. It uses eleven measured coefficients per parity. Theorem 258 permits work directly with the undifferentiated jump. For a separate structural result read **Theorems 250–252, pages 727–735** on the largest representable finite moment vector on a prescribed interval.

## Attempts to falsify Theorems 238–249

The line reviews are grouped by source and include the hypotheses and computations that must survive reuse. No counterexample to these statements was found with those hypotheses in place.

| Result | What the audit established |
|---|---|
| [238](ObservReview126.md) | Kept the forward check on the proposed positions and the constrained zero coordinate. Recomputed a transfer bound with a different exponential majorant. One must average the two derivative blocks before inversion and apply the output row before correcting the right inverse. The resulting charge stays below 6.33 in the stated units. |
| [239](ObservReview126.md) | Checked the direction of the transposed recurrence, lower amplification, simultaneous sign choices and first affected Taylor coefficient. These are independent analytic perturbations of finite equations. The writer is not claimed to have made such errors. See also 260. |
| **[240](JetReview126.md)** | Regenerated the degree-221 chart and all twelve tracks of 10000 return solves. The chart text and decoded track values match. [Independent transfer](../computations/jetcheck126.py) uses unscaled products, paired roots and another exponential recurrence. Take the analytic spatial comparison before projecting the mesh jets. The smaller endpoint interval at order 14 contains zero individually. Both parity combinations are strictly positive. |
| **[241](JetReview126.md)** | Checked the shrinking algebra norm at each length, the last fast coordinate on its own long chart, the real stationary inverse, fixed-order passage and the sum of consecutive differences. A uniform error on a fixed disk would not identify all the jets on shrinking disks. The derivative conclusion is local. |
| [242](ObservReview126.md) | Reintegrated the beta law and checked the first angular debit without rounding it to 1482. The disk argument needs the real coefficient reduction and the four initial nonnegative coefficients. See 254–258 for alternatives. |
| [243–244](ObservReview126.md) | Checked the order of the almost-everywhere hypotheses, the coincident common measure, the sign after dividing by the positive variable and strictness. Both abstract comparisons remain fully verified in the older Lean modules. |
| [245](ObservReview126.md) | Checked both starting expectations, the two crossings and the late estimate. Normalizing by the comparison density gives a stronger test in 259. The step conclusion still needs nonnegativity of the ordered multiplier. |
| **[246](TailReview126.md)** | Kept the analytic start at \(S^9\) and physical start at \(S^{12}\) separate. The fast error estimate at the last negative half uses the smaller actual mesh. Checked the outgoing displacement before inversion, the translated grids, both radial ends and the logarithm including the analytic part. |
| **[247](TailReview126.md)** | Checked orientation at both cuts and the difference between the differentiated and primitive jumps. Twelve integrations by parts give the positive constant term at zero and negative upper boundary terms. The density used over the common interval must stay fixed as the index changes. Beyond the local disk the long contour estimates are still required. |
| [248](TailReview126.md) | Kept the two parity constants and the exponentially small independent coefficient errors. The negative leading difference survives the error only after treating the shared integral as a single difference. |
| **[249](TailReview126.md)** | Rechecked interpolation with a rescaled coefficient norm and the separate conversion back before charging independent errors. Strict positivity is for finite vectors on a specified interval. It does not supply one measure for all orders or an obstruction on every larger interval. |

## How close is the sign criterion?

Write \(\rho=1.10,\ t=10u,\ 0<u<.10\). The signs and the factors \(2\pi i\) are those of Section 669. The following comparisons require the specified regular two-cut continuation to this radius, the earlier physical inputs and the observations. For \(q\) the squared sum of the real angular coefficients at indices \(i\ge227\) must be at most \((10^{21})^2\). For \(\widetilde q=11G/u^{11}\), use the primitive angular coefficients at \(i+1\) with squared sum at most \((4.4\cdot10^{18})^2\). Here \(G\) is the oriented primitive jump divided by \(2\pi i\). These are alternative tests.

For the floor \(-10^{30}Q t^k\), use either row for the relevant jump on both parities.

| Jump | \(k\) | Sufficient \(Q\) | Comparison fails at \(Q\) | Limiting \(m\) |
|---|---:|---:|---:|---:|
| \(q\) | 0 | 42.55 | 42.60 | 281 |
| \(q\) | 4 | 1165 | 1166 | 273 |
| \(\widetilde q\) | 0 | 42.09 | 42.12 | 281 |
| \(\widetilde q\) | 4 | 882.6 | 883.45 | 273 |

The sufficient and failure values differ by at most 0.12% of the respective sufficient values. This comparison is in the **projected angular problem**. The witnesses retain all prescribed lower readings and four jump coefficients per parity. Their negative Fourier modes are free and they need not solve the physical stationary equations. The critical indices of this test do not predict physical failures at those indices.

### Why eleven readings help

Adding back the permitted adverse floor gives a nonnegative measure. Dividing each coefficient by its angular allowance puts the earlier eleven readings and one candidate failure into a twelve-coordinate moment problem with Euclidean error at most one. The [double-root calculation](../paper/Cone126.tex) builds a polynomial nonnegative on the whole positive axis. Its pairing rules out every such failure. A positive atomic approximation close to the double root gives the reverse examples.

* [Ball calculation](../computations/cone126.py) and [log](../computations/cone126.log) use the two-column Gram projection with dyadic midpoint proposals. Exact orthogonality gives the double zero. Sign changes and the separation comparison use complete enclosures. The proof of the zero does not use an interval merely containing zero.
* [Rational calculation](../computations/rational126.py) and [log](../computations/rational126.log) recompute the truncated masses by expanding powers of \(1+u\), make new rational boxes, orthogonalize in a different order, divide twice exactly and check every quotient coefficient strictly positive. The squared comparisons hold on the full boxes. All 290 certificates passed. Both methods share the earlier readings, amplitude enclosures and normalization. The large-index bounds are proved separately in Sections 737, 740 and 742.
* A floor can be relaxed at isolated or small adverse regions. For a separating polynomial \(P_c\), charge only \(\int P_c\,d\mu^-\) in the normalization of Section 739. It must stay below the proved gap \(-c\cdot v-\|c\|_2\). On the direct rows retain the corresponding original loss allowance. The double root can make this much cheaper near its location.

### Other routes and the information limit

With the weaker one-sided angular assumption starting at 249, [Sections 732–737](../paper/Signed126.tex) give a sharp signed-prefix cutoff determined by 417. It is enough to check the normalized prefix against \(-1\) through .005813 and \(-B_*\) through .10, strictly at the terminal point. The common adverse weight first drops to one near .00506249, controlled by 404. The corresponding primitive weight reaches one near .00823550, controlled by 386. [Arithmetic](../computations/adverse126.log). Jumps alone cannot bound an arbitrary polynomial added at order 249. This is why an angular or analytic estimate remains necessary.

[Section 743](../paper/Observ126.tex) improves the ordered alternative in 245. At angular norm \(10^{21}\), the allowed upper parameter is \(7.74\cdot10^{32}\), and the multiplier can have either sign. For the difference test with angular norm \(10^{20}\), the nonnegative condition gives \(2.99\cdot10^{32}\). [Checks](../computations/obscheck126.log).

[Sections 744–745](Sites126.md) isolate another limitation. A chosen 423 exact small sites, the four large sites and every lower jet still allow opposite displacements exceeding 40.15 each at order 251 in the independent residual model. At any 424 exact small sites with the same other information the diameter falls below 8.353. With reflection and the positive real site fixed it is below .219. The archived readings have errors. This theorem concerns exact data in that comparison class. [Calculation](../computations/sites126.log).

## Prescribed support and the remaining physical work

[Theorem 251](../paper/Local126.tex) extends the proved local increase from \(10^{-180000}\) to \(10^{-820}\) with the additional analytic short-chart and assembled inverse inputs. This still covers only a tiny fraction of the contour needed above. The physical support window in [Theorem 250](../paper/Edge126.tex), for fixed admissible width \(h\) and \(T=mh\), has leading degree \(T/2\) with an explicit Airy correction of size \(T^{1/3}\). Theorem 252 sharpens the rounding estimate with constant shift \(-2-13h/2\) for sufficiently large \(m\) at fixed width. It leaves undecided any integer inside the stated narrow band. The asymptotic statement gives no uniform starting index for this rounding refinement.

**Next proof attempt.** Test the undifferentiated primitive on the banks and on the circle together. First establish a quantitative continuation to the proposed domain or explicitly recompute the comparison at a reachable radius. Try to verify the adverse integral of each short polynomial directly, keeping the angular modes separate. A large positive excursion in isolation is harmless. Without continuation, the independent route remains \(u_m\ge-454.75\) or the earlier square test through the unresolved range. For fresh numerical runs, retain the true residuals and pre-padding dyadics. Solving just order 251 would extend the prefix by one. It would leave the permanent onset question open.
