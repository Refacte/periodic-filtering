# All 215 paths and the additional 27 corrections

[Theorem 272](../paper/Verified128.tex) · [Transfer proof and hypotheses](TransferReview128.md) · [Terminal comparison](PhaseReview128.md) · [Independent raw and corrected checks](../computations/evidence128.log) · [Original grid only](../computations/readout128.log) · [Exact integer proof](../lean/arithmetic128/Measured128.lean)

## Which reading is justified

The original full sweep supplies every raw residual required by Theorem 262. The new transpose calculation and the preserved dyadics give the longer signed prefix **through 256** with the original terminal proof, without assuming the old decimal writer. The additional scalar replay, midpoint accuracy and radius-1.08 hypotheses give **through 260** by a pointwise bound. The empirical mean test on these same raw bounds **fails**. The proof through **261** uses a different mean estimate. It keeps every original Fourier center.

All statements retain the physical branch, chart, replacement, normalization, tube and enclosure hypotheses of the cited reviews. The success of an executable does not establish the underlying analytic hypotheses. In particular, a finite signed prefix does not imply permanent onset.

## Recorded calculations

The 215 independent paths account for all 429 points by conjugacy. The two pilot files at indices 0 and 53 agree byte for byte with the preceding calculation. The [execution ledger](../computations/circle128/runs.jsonl) gives one successful result for every other index. Four interrupted attempts produced only proposals. Paths 210, 211, 212 and 213 were recomputed from scratch. Only completed results enter the calculation.

The exact checker verifies both components of every original dyadic against the frozen CSV. It parses each displayed decimal upper bound as center plus printed radius. In particular the retained upper bounds on the raw incoming maxima and fold maxima respectively satisfy
\[
 \max R_i<2.09123\cdot10^{-1172},
 \qquad \max F_i<1.221\cdot10^{-1175}.
\]
The weighted mean of the printed incoming upper endpoints lies between \(3.25317\) and \(3.25318\) in units \(10^{-1173}\). It exceeds 1.68 in these units. This does not lower bound the true numerical error. It rejects a proposed upper-bound argument. Accordingly [the original readout](../computations/readout128.log) reports the failed test. Its hypothetical calculation with a smaller mean must not be confused with the subsequent lines using only those original logs.

## Returning each improved solution to its old center

For 27 of the larger incoming bounds, [refine128.py](../computations/refine128.py) regenerates the original proposal and checks the original position exactly. The list in [more128.py](../computations/more128.py) is fixed. One further sweep at 1200 digits produces a new exact dyadic position \(y'_i\), fold parameter and proposed states. Accuracy of this update is **not** used as a proof. At the new position a fresh validation at 1220 digits resets the terminal midpoint, checks all ordinary and fold residuals, exactness and all guards, and includes stronger terminal checks. In particular the 20,999 ordinary rows include the one adjacent to the new terminal state. The maximum at the fold is recorded separately.

The updated start routine is the same function in [station121.py](../computations/station121.py) with the degree, scale and complex branches used on this grid. Its time residual must be below \(10^{-1180}\) and the box is enlarged by \(2\cdot10^{-1180}\) per component. This is a subset of the old local comparison range around the new proposal. The same derivative bound for the fixed point and the same branch apply. In particular \(|U|>19400\) and \(|\sigma|<2\) in the time neighborhood, giving contraction there. The terminal value is evaluated by Horner on the enlarged ball with all 2002 coefficients per row. This is the finite equation. The program checks the discrepancy from the chosen midpoint directly below \(10^{-1176}\), without the sharper midpoint replay assumption. The proof of passage to infinity remains separate. All 27 successful [refinement records](../computations/refined128/runs.jsonl) also have incoming and fold upper bounds below \(10^{-1176}\).

For each such position the exact shift satisfies
\[
 |\Delta_i|^2 = (\Re y'_i-\Re y_i)^2+(\Im y'_i-\Im y_i)^2<10^{-2330}.
\]
The original and replacement sweeps only have to certify the same local solution. The original guards and the new proof guards put them in the same uniqueness tube, including the bound \(2\cdot10^{-37}\) at the fold. Do not combine row residuals of different paths within a single inverse application. First apply the entire pointwise estimate to the new path. Then return its error to the original center. The factor is bounded by
\[
 \left|\frac{-\log(1-z)}{2z}\right|
 \le\frac1{2(1-\rho)}<.501,\qquad \rho=6381510/10^{12}.
\]
Thus \( .501\cdot10^{-1165}+2.39\cdot10^{10}10^{-1176}
 <2.39\cdot10^{10}10^{-1175}\). Here the second term accounts for the incoming residual, while terminal and fold costs retain their own slots. This gives the **effective charge** \(\widetilde R_i=10^{-1175}\) on those 27 nodes. It does not relabel an old path as having a smaller residual. Use the upper endpoint of \(R_i\) on every other path. For the 188 other input positions keep the extra scalar and midpoint premises of the stronger argument.

Weight zero index once and all nonreal pairs twice. The rational mean of the effective charges is below \(1.420\cdot10^{-1173}\). With \(F_i<10^{-1171}\) and \(T_i<3\cdot10^{-1172}\), the stripped mean error is at most
\[
 (2.39\cdot10^{10}\cdot1.420 +4\cdot100+1.15\cdot10^7\cdot30)\,10^{-1173}
 <3.429\cdot10^{-1163}.
\]
The more conservative mean allowance on page 766 is therefore valid. [The strengthened transform](../computations/transfer128.log) gives \(4.41232<X_{261}<47.93884\). The distinct mean used at order 261 keeps the entire original 429-point Fourier transform unchanged. At 262 even the sum of the two fixed cost bounds exceeds 67. No sign at that order follows from this calculation.

## Independent checks

[The Fraction reader](../computations/evidence128.py) tests the original ledger and all extra proposals. A further 645 original and 81 refinement mutations are rejected. [The Decimal reader](../computations/witness128.py) expresses displayed upper endpoints exactly in units \(10^{-1250}\) and both absolute coordinate changes in units \(2^{-4200}\), verifying integer representability. [The Lean proof](../lean/arithmetic128/Checks.log) checks the indexed list, both peak tests, the counts, \(10^{2330}(x^2+y^2)<2^{8400}\) for the scaled shifts, both mean comparisons, the stronger price and the shift debit by kernel reduction. In these units the threshold for the unnormalized weighted sum is \(429\cdot168\cdot10^{75}\), and the new upper comparison uses 142 instead of 168. The Lean list and the checks apply to these integer inputs. They do not formalize the upstream conversion and physical proof.

The inexpensive checks run from the [computations directory](../computations/README.md) with assertions enabled.

    python -B evidence128.py
    python -B readout128.py
    python -B arg128.py
    python -B witness128.py

For the separate integer checks see the [Lean instructions](../lean/README.md) and [verification program](../lean/verifyMeasured128.py).

To recompute the paths, use fresh external directories. The first command below copies the two pilot files and generates the other 213. Replace the paths with unused directory names on the local machine. Both runs require the pinned dependencies and have substantial cost. Run the two original pilots individually with residual127.py if desired.

    python -B paths128.py 4 ../fresh-original
    python -B more128.py ../fresh-refined 4
    python -B transfer128.py ../fresh-original

Compare regenerated ledger contents by index, exit, digest and numeric evidence. Clock readings and completion order will differ. Preserve the recorded directories and inspect any differences before using a new run.

## What it would take at 262

There are two fixed estimates and a separate charge for the observation errors. For \(k=261\) the particular bounds in Section 763 cost 12.19958 for the infinite replacement and 55.03093 for the alias, both rounded upwards. The stronger conditional estimates of [ReachReview124](ReachReview124.md), Parts 3.1–3.4, would instead bring those prices below \(9\cdot10^{-12}\) and \(9.98\cdot10^{-10}\), respectively. This uses the degree-951 split, the two-radius interpolation on identical finite polynomials, the extended finite frame and the improved comparison on the moving disks from infinity. The degree-62 held polynomial has already been accounted for in the direct center. The smaller fixed costs are insufficient by themselves.

[The comparison script](../computations/next128.py) uses precisely the same positive multiplier and the order-262 center of the direct transform. That center exceeds 25.96. A mean **stripped output error** below \(3.429\cdot10^{-1167}\) now suffices, since the multiplier is below \(7.542\cdot10^{1167}\) and the fixed charges together are below \(1.01\cdot10^{-9}\). With the actual multiplier, the resulting lower endpoint exceeds .10. This target asks for approximately ten thousand times the accuracy required in the present effective mean calculation.

One sufficient input is a fresh proof sweep at each index with \(R'_i<10^{-1180},\,F'_i,T'_i<10^{-1176}\), and \(|y'_i-y_i|<6.8\cdot10^{-1167}\), using the same guards and branch. Price each sweep before translating its center. Then
\[
 2.39\cdot10^{10}10^{-1180}
 +(4+1.15\cdot10^7)10^{-1176}
 +.501(6.8\cdot10^{-1167})<3.421\cdot10^{-1167}.
\]
This step leaves the 429 original positions in the Fourier calculation. The stationary root bound is required at the new position. All 27 new proofs meet these stronger input inequalities, with the shifts below \(8.67\cdot10^{-1168}\). The other 188 lack comparable evidence. In particular the maximum on the improved subset cannot be extrapolated by symmetry to the rest of the independent grid.

A proof using entirely new centers would instead have to recompute the transform. That route could amortize the work over several further orders if terminal accuracy is tightened at the same time. Neither calculation would replace the physical angular bound.
