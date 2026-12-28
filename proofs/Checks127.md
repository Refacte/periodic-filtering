# The angular test and two pilot paths

This review records the estimates available at stage 127. See the [proof guide](README.md) and [latest finite comparison](Progress132.md) for subsequent results.

**Onset at 230 remains open.** With the existing physical and writer assumptions, the negative interval ends at 229 and the positive interval runs from 230 through 250. Permanent onset is 230 or at least 252. Without the writer premise retain the older result through 247 under its own assumptions. The first unresolved order on that route is 248. The very remote sign theorem still leaves an interval too large for consecutive computation.

## What to read first

1. **Pages 755–758, Theorems 265–266.** The jump and the normalized primitive are positive throughout the original collar \(0\le u\le2^{-235}\), under the analytic and numerical hypotheses on page 755. The missing input can now be stated on this collar itself. The full argument uses [PhysicalReview127](PhysicalReview127.md) and its [scalar checks](../computations/physicalcheck127.log). It deserves independent review, particularly the varying spatial truncation and the identification with the actual stationary branch. No estimates on the much longer cut to 1.10 are being assumed for this new criterion.
2. **Pages 762–764, Theorems 270–271.** Even with both actual jumps and all earlier readings fixed, one can add a polynomial in modes 250 and higher. The sharp projected secant price for failure in that class lies between \(1+1.02261\,10^{-34}\) and \(1+1.02263\,10^{-34}\). The optimization reduces to at most two adjacent even integers once the exact first two physical amplitudes are specified. The current amplitude enclosures do not resolve the integer. The leading index is about \(1.12926\,10^{37}\). This is a property of the norm test. It does not locate a physical sign change.
3. **Pages 752–754, Theorems 263–264.** The support window now has effective rounding throughout the stated remote range for every nonnegative endpoint mass, including the unsubtracted sequence. Along either parity the degree stays fixed or rises by one. There is an exact finite matrix criterion for when a mass can buy one more degree. The result requires the density bounds of Section 748 at the chosen width. The bound on \(W'\) from 265, for example, permits \(h=10^{-173}\) with \(\eta=10^{-167}\) on its premises. This is a support result, distinct from onset.

## Line audit of 250–260

I found no counterexample to the stated implications with their full hypotheses. Several tempting stronger inferences fail. The supplements give the detailed tests and proof obligations.

| Theorem | What mattered under scrutiny |
|---|---|
| [250](JacobiReview127.md) | The logarithmic moments are common on a parity. Compress with the unnormalized constant. At the top odd degree keep multiplication between the two vectors. The upper obstruction is on the specified short support only. |
| [251](PhysicalReview127.md) | Use the relaxed 1.1 state bound on the .2 spatial circle. The smaller inverse disk has its own bound. Restore spatial cancellation before using Schwarz. At the assembled join use the right defect followed by the inverse on the correct side. Use the smaller mesh disk in each comparison. |
| [252](JacobiReview127.md) | Restore the mass at zero for even truncations using the square of the node polynomial. The shift in the turning parameter agrees across both parities. In the Wronskian estimate the limiting solution supplies exponential decay, while the finite solution needs boundedness and convexity. A rate is indispensable for rounding. |
| [253–254](ConeReview127.md) | The terminal atom cannot be discarded. Strictness at the threshold comes from the first interval for positive \(k\), or the terminal premise at zero. The analytic witnesses allow tuned earlier readings. Threshold index 417 reproduced. |
| [255–256](ConeReview127.md) | A common weight must dominate each mode almost everywhere. The reversed derivative on the negative ray cancels the change of parity. The factor \(m+1\) changes both the angular price and the primitive majorant. Indices 404 and 386 reproduced. |
| [257](ConeReview127.md) | Norm control starts at 227. There are eleven lower readings of the right parity. The target coordinate has positive separating coefficient. The two witness costs squared are below .998704 and .998758. |
| [258](ConeReview127.md) | Norm control now starts at 228. The factor \(i+1\) cancels only after changing the angular unit. Exchange the parity of the two kernels, adjust the constant and transform the cubic. The costs squared are below .999627 and .998685. The reverse examples do not constrain negative frequencies or satisfy a stationary equation by construction. |
| [259](SampleReview127.md) | The sign test uses a normalized likelihood ratio. The separate step test requires the sign condition on the multiplier. Check both ends of the crossing and the coincident anchor price. Independent integration recovers rows 261 and 249. |
| [260](SampleReview127.md) | The construction uses selected sites and the converse arbitrary exact sites. Keep conjugation closure for the reflected count. A twice denser grid and a separately multiplied polynomial give shift above 40.15361 and diameters below 8.35242 and .218321. No corresponding noisy-site converse was established. |

The [integration replay](../computations/reviewcheck127.log) checks the three switches by comparing powers at both ends of each interval. It recomputes the moment costs by integration by parts. The [integer generator](../computations/proofs127.py) and [Lean proof](../lean/Cert127.lean) replace reliance on numerical double-root detection. The general recurrence is Theorem 261. All 290 lists pass the kernel tests with strict normalized gap above 1.00008. These boxes use the inputs in the original tables. Physical input enclosures remain external.

## A two-path test

[Theorem 262](../paper/Checks127.tex) uses only final proof residuals and the earlier branch and tube assumptions. Recomputing the terminal value is essential. On the first incoming step the initial error is no longer negligible in the smaller units. The stricter regular tolerances absorb that error immediately. [pilotcheck127.py](../computations/pilotcheck127.py) independently checks the multiplier columns and lower bounds using the dyadics and the arithmetic of [samplecheck127](../computations/samplecheck127.py).

| Saved evidence | Incoming upper bound below | Fold upper bound below |
|---|---:|---:|
| [0](../computations/pilot0v127.txt) | \(1.12\,10^{-1175}\) | \(3.65\,10^{-1176}\) |
| [53](../computations/pilot53v127.txt) | \(6.51\,10^{-1174}\) | \(2.04\,10^{-1176}\) |
| Required on every path | \(10^{-1148}\) | \(10^{-1138}\) |

Both paths were freshly generated through all 21000 sites with the higher precision pair. Both final positions agree exactly with [positions124](../computations/positions124.csv). An initial comparison of raw mantissas and exponents rejected equivalent dyadics. The current code compares exact represented numbers at sufficient precision. The writer's final proof call is instrumented only to record the norms it already evaluates. The final terminal discrepancy still uses the original separate assertion. Keep complete successful transcripts. Their reader cannot replace rerunning the writer if its provenance is in question.

This test covered only two paths. The [full grid](Mixed128.md) was computed subsequently. If they pass, the four new lower bounds are 28.54, 28.28, 27.98 and 14.90. The fixed charge at 255 already exceeds 5390. The [separate five-step analysis](SampleReview127.md) is conditional on intermediate residuals or a stronger local midpoint model. The requested precision alone does not imply the latter, as the inexact input in [the independent replay](../computations/reviewcheck127.py) demonstrates.

For a fresh run in a separate evidence directory use the pinned environment and redirect standard output without changing the recorded package. With i replaced by the node number and DIR by the external directory, use the pattern below. Require successful exit for each process. The full reader requires all 215 files with their actual indices.

    python -B residual127.py i > DIR/pilotiv127.txt
    python -B pilotcheck127.py DIR
