# Independent validation on the 429-point circle

[Original validation](Progress131.md) · [New effective comparison](RadiiReview132.md) · [New proof](../paper/Evidence132.tex) · [Values and charges](../computations/read132.log) · [Ledger](../computations/circle132/runs.jsonl)

## Procedure and evidence

All 215 independent node representatives were recomputed. Each validation includes the full terminal chart, 20,999 ordinary sites and one fold, hence 4,515,000 site pairs across the final grid. The coordinator uses the old ordering to schedule tasks. No ordinate in the new Fourier sum is inherited. The old grid is used only to test the consistency of the new positions. Test runs mixing complete and incomplete results were excluded.

[The solver](../computations/refine132.py) raises chart evaluation precision, then uses proposal passes at 195, 349, 640, 1150 and 1365 digits after a 144-digit start. The final witness uses an independent residual sweep at 1420 digits. The time residual allowance is \(10^{-1360}\) and the component radii are \(2\cdot10^{-1360}\). Every time and chart calculation is redone. The sweep uses the entire terminal enclosure before recentering. These computations rely on the analytic branch, orbit and projection arguments and the correctness of the interval library and execution. The precision of a proposal itself certifies no sign.

[The reader](../computations/evidence132.py) checks the two driver hashes and each original output against the ledger, one-to-one coverage, UTC ordering within attempts, successful termination, exact dyadic positions, comparison with the preceding positions, positive upper bounds and distinct nodes. It rejects five damaged records per node. The total is 1,075 rejection tests. [The independent charge calculation](../computations/witness132.py) compares scaled decimal integers at \(10^{-1410}\) with rational parsing and shifts relative to positions124 on the \(2^{-5000}\) lattice. The multiplicity is one at zero and two elsewhere. With R the incoming maximum, T the terminal bound and F the fold bound, the propagated price is
\[
 23900000000R+11500000T+4F.
\]

[The transform](../computations/read132.py) uses the new mean and the direct negative Fourier phase. A second route convolves the raw transform with 300 logarithmic coefficients and charges higher powers. The third uses the held polynomial, charging its aliases explicitly. All 81 frequencies agree within the tested enclosures. These are distinct calculations sharing the data and the same arithmetic backend. Each signed result includes the gauge addition with its own sign, held-polynomial allowance, measured mean, analytical replacement and aliases. The two effective analytic estimates use the same critical identification as before. Neither uses the new asymptotic estimate or any assumed finite sign.

## Results

All 52 old intervals overlap the new enclosures. The full mean is bounded by \(3.10685\cdot10^{-1355}\). The peak indices for the three unweighted residuals R, T and F are 59, 46 and 115. The signed transform clears the old target at 279 with \(X_{279}>23.14164\). The final intervals below are rounded outward.

| n | Lower bound | Upper bound | Upper charge from position measurements |
|---:|---:|---:|---:|
| 306 | 20.40012072 | 20.40012073 | \(1.82\cdot10^{-9}\) |
| 307 | 20.32638574 | 20.32642275 | \(1.86\cdot10^{-5}\) |
| 308 | 20.06600524 | 20.44248859 | .188241 |
| 309 | −1888.948 | 1929.184 | 1909.065 |

The worst lower bound for the centered difference occurs at k=307. Using the rounded integers and the upper bound on the reserve gives
\[
 \frac{2088814325721377}{4441691137686696}>.47027.
\]
The interval calculation before that rounding gives a lower bound above .470275. The first 36 frequencies in the initial block consume zero adverse budget, leaving 236 entries in that block. The four-term first-residual test also gives zero at every measured transition with a margin above .11096.

The midpoint at 309 is about 20.118 but its interval includes both signs. The effective replacement charge is below .001244 and the alias charge below .0000383. The propagated measured uncertainty dominates. The sufficient next threshold for continuing at zero cost is
\[
 X_{309}>\frac{307\cdot306}{226\cdot227}(1+(287/311)z_{306}).
\]
The right side is below 19.14636. Merely reducing the two analytic charges leaves the obstruction intact. There is also a limitation on selective refinement. Keep the present center, the additive absolute price rule and the current threshold fixed. Even if all changed charges are set to zero, at least 212 of the 215 must be changed to certify the next positive sign. All 215 must change to certify a zero-cost step. Indeed the four smallest individual weighted contributions to the final price already sum to more than 20.432, and the smallest alone exceeds 4.9337. The center is below 20.118 and the threshold exceeds 19.146. The [allocation calculation](../computations/strip132.py) uses a lower amplification bound with conservative rational constants. These counts do not apply to a different center or a signed residual calculation.

The central analytical question is whether the finite signed response has a uniform adverse-energy bound.

[The signed table](../lean/endpoints132/Readings132.lean) uses outward millionths. The sign and cost implications for real inputs are separate from [the arithmetic check](../lean/arithmetic132/Measured132.lean) on the measured mean. See [the boundary of verification](../lean/README.md). [The strip test](../computations/strip132.log) inverts the triangular first-residual rule in groups of four with the true incoming intervals. These groups are aligned with the block beginning at 272. This is an implication of the same measured data, not an independent measurement of the residuals.

## Reproduction

Use the environment specified in [the earlier numerical record](Progress130.md), including python-flint 0.9.0 and FLINT 3.6.0. From the [computations directory](../computations/README.md) run with assertions enabled.

    python -B check_all.py review132 spacing132 slope132 tangent132 velocity132 uniform132 sector132 alias132 evidence132 read132 witness132 sample132 strip132
    python -B check_all.py

Follow [the separate instructions](../lean/README.md) for kernel replay. To repeat the expensive trajectory calculation in a working copy use one coordinator and a new empty sibling directory. The last numerical argument controls worker count. The recorded run used 18.

    python -B paths132.py ../repetition132 4
    python -B evidence132.py ../repetition132
    python -B read132.py ../repetition132

Use the same pinned versions. Compare by node, since process order and timestamps differ. The standard transcript suite checks the saved node records and recomputes the subsequent calculations. It does not run that large grid again.
