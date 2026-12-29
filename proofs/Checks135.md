# From the intermediate grid to an effective finite recurrence

[Paper](../periodic-filtering.pdf) · [New sections as source](../paper/Effective135.tex) · [Lean scope](../lean/README.md) · [Previous data and solver](Solver134.md)

## Read this first

The question is whether the signed and positively rescaled physical coefficients $X_n$ are positive at every $n\ge230$. The negative $X_{229}$ and positive $X_{230},\ldots,X_{370}$ survive on the hypotheses of the earlier paper. The permanent index is either 230 or at least 372. Existence of the eventual positive tail is inherited. **This edition does not prove permanent onset at 230.**

The proofs span §§957–983. For the central analytic result start at §§970–979. For the first block and the new sign test read §§980–983. The [correction in §963](../paper/Erratum135.tex) is incorporated into the center and measurement price in the present §940. The [solver guide](Solver134.md) uses the corrected diagnostic.

## Audit of 351–364

| Statements | Finding and supporting evidence |
|---|---|
| 351–354 | [Chart, wall and derivative audit](ChartReview135.md). Keep the terminal position fixed while comparing upper trajectories. Replace it by the solution only in the fold fixed point. For two distinct perturbed branches the feedback reciprocal is required. The high-order Jacobian estimate is an estimate of the averaged blocks on the specified tube. |
| 355–356 | The two degree refinements have different roles. The 917 chart enters the alias proof, never the measured data. The 4001 terminal has a shorter full-order certificate. The 489-node mean charge supplements the pointwise guards. [Rational checks](../computations/chart135.log). |
| 357 | [Detailed review](GridReview135.md). The indexed loop uses factorials, so the off-by-one error in the following unused diagnostic has no effect on the 100 intervals or 98 differences. [Exact audit](../computations/audit357.log). |
| 358–361 | [Line review](EnergyReview135.md). The exact support translation allows arbitrary initial base values and a finite path. Strict positivity at equality needs the strict predecessor bound. The sharpness construction is for general scalar paths, with old steps accounted for at the moving origin. The queue work count is amortized. |
| 362–363 | [Contour review](Contour135.md). Compactness, strict normal jumps, localization of the best mesh angle, two separate uses of the radius and the exterior intervals were checked. [Fresh derivative integration](../computations/contour135.log) gives the same threshold of approximately 3.994801980322 for this asymptotic test. |
| 364 | [Endpoint and restart review](EnergyReview135.md). The exact transition is $k\ge2j-12$. On dropping the first edge the needed strict reverse inequality is $k<2j-8$. After the restart the maximum weight sum is between 4.18375640830 and 4.18375640831, attained at 371 through 733. |

I found no counterexample to the fourteen stated conclusions on their declared assumptions. The checks include the earlier numerical proof chain and fresh independent calculations. No new high-precision physical trajectory was generated. A stored trajectory log and the correctness of the numerical branch identification are different kinds of evidence.

### Correction and limit of the measurements

Advance the position weight by $A/369$, since $W_k=A^k/(b(k-1)!)$. The corrected position center at order 370 is about 6.74201689879, with measurement charge 27.99524683018. The [new reader](../computations/read135.py) reproduces everything else in the [prior output](../computations/read134.log). See [corrected output](../computations/read135.log). The error was confined to the last diagnostic. Use the corrected reader for future comparison.

Theorem 368 gives opposite scores in the relaxed interpolation problem. Both polynomials agree with the 489-point interpolant through order 369, fit the two complete grids' individual tolerances and interpolate all twelve prescribed high-precision complex values. [Certified construction](../computations/ambiguity135.log). The comparison uses the first disk allowance and can put zero in the other disk components. It deliberately imposes observations from three different truncations on one function. It neither identifies those finite solutions nor constructs two physical branches. It shows why using just these bounds as interpolation data cannot certify the sign.

In the old 489-point model, at an unchanged center the mean price must fall below roughly $1.2175\,10^{-1615}$ to certify the new sign with the listed allowances. Even dropping selected point prices to zero would require at least 165 upgrades to meet that sufficient test, holding the others and the center fixed. [Conditional comparison](../computations/targets135.log). This is specific to the price formula. It is no lower bound for an improved stationary solver.

## New results and the remaining work

* **365–367.** The potential gives a sharp excess above a sustained cost rate. The root estimate uses opposite parts of a shared error on successive steps. Errors bounded by $\delta/i$ change an optimized debit root by at most $\delta\sqrt{\log(2)/48}$ on a shortest window. The constant and power are sharp for unrestricted comparisons. Sharpness does not require an adverse physical sequence.
* **369–370, 375.** The lower convex hull gives the exact endpoint for arbitrary suffix budgets. The signed version keeps the measured initial reserve and favorable predictions. With decreasing transformed incremental slopes it gives the exact worst value over every path and end under all interval constraints, using a single moving index. The extremizer can depend on the end. Forecasts are fixed, independent of the optimizing errors. [Signed tests](../computations/signedhull135.log), [including the extension across all intervals](../computations/budget135.log).
* **371–374.** [Proof and constants](Stationary135.md). The measured terminal is no longer needed for the *approximation theorem*. A chain with cutoff $192K$ and spatial degree $24K+1$ has replacement error below $3^{-K}$ at every covered order. There is a signed result uniform in the intermediate cut, as well as an alternative using only a finite stationary solve. The latter admits $12K$ samples at stated precision. This estimates the terminal and sampling errors, not the actual magnitude of the output.
* **376.** A single verified initial reserve absorbs the adverse discrepancies of every covered approximation, even if different cuts are used at different steps. Starting the two forecast recurrences at 5.7809, the true values strictly dominate them under an allowance of $10^{-7}(370/k)^{14}$ per difference. The threshold power 13 is exact for this comparison with a fixed reserve on an infinite horizon. It is not a necessary rate for positivity.

For a first-block attempt, take the 87 remaining steps on each parity. It suffices to bound total adverse cost by 1.1044 per parity, or bound each adverse difference by $1.0602(1-r_i)$. These bounds have **not** been certified for the physical differences. For the degree-4001 construction at site 21000, [seven of 373 representatives](Solver134.md) are available. Theorem 384 settles the forecast on a remote tail. There remains a finite interval beginning at order 370.
