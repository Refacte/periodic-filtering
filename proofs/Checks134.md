# Stationary signs and the order-543 computation

[Research manuscript](../periodic-filtering.pdf) · [Reproduction and data](Solver134.md) · [Lean scope](../lean/README.md) · [Theorem index](../lean/StatementMap.csv)

The [present §940](../paper/Observed134.tex) incorporates the [correction in §963](../paper/Erratum135.tex) to the diagnostic for the next coefficient.

The paper asks for the least index after which the rescaled coefficients $X_n$ are all strictly positive. The sign convention and the map from the physical coefficients to $X_n$ matter. For the normalization see [Section 839](../paper/Station130.tex). For the physical, analytic and numerical hypotheses see [Section 887](../paper/Notes133.tex). See §§927–956 for Theorems 351–364.

## Adversarial review of Theorems 336–350

The linked reviews follow source lines, including displays, and identify the input of each inequality. No counterexample to the stated conclusions survived these checks with the stated hypotheses. Several readily made changes would invalidate a proof.

| Theorem | Line review | What the argument needs |
|---|---|---|
|336|[Critical weights](CostReview134.md)|Control the signed critical direction before estimating the transverse component. The positive weights are normalized using the limiting row. Their very high concentration cannot control an unknown initial response.|
|337|[Row propagation](CostReview134.md)|A product estimate for the entire logarithmic window and a summable error along the infinite tail. Pointwise row bounds alone do not give the same result.|
|338|[Moving disks and terminal](TubeReview134.md)|The delayed upper state is evaluated at the current radius, so it incurs the spatial shift $(1-2.02/j)^{-1/2}$. Decreasing the radius first would miss part of the tail. One must prove the higher-order wall on its own and control the change back to the fixed frame.|
|339|[Prescribed positions and jets](TubeReview134.md)|Multiply the coefficient bound by the full predictor bracket, including the gauge. Keep the exact lower jets at the same prescribed position. Multiplying the frame series after extracting the top coefficient loses lower-order cross terms. The reciprocal Abel weights decrease and the limit at infinity is required.|
|340|[Measured proposal](TubeReview134.md) and [residual proof](ResidualAudit133.md)|Compare the finite chart at the proposed position. The return through the fold is a whole-jet operation before one reads a slot. The older broad proposal bound with exponent 28 suffices. Applying exponent 5 to the measured residuals needs a separate inequality, now proved in [Section 931](../paper/Compact134.tex).|
|341|[Spatial scaling](ConformalReview134.md)|Check the polynomial factor and the uniform starting radius for the induction. The constants for a single fixed order cannot simply be used at increasing orders.|
|342|[Comparison of terminals](ConformalReview134.md)|The consecutive difference estimate is used before passing to a limit at fixed coefficient. The resulting exponential comparison has a restricted range.|
|343|[Conformal weights](ConformalReview134.md)|Use a common analytic argument for both fields and bound the composed products. The domain of the analytic solution and the domain of inversion play different roles.|
|344|[Remote sampling](ConformalReview134.md)|All constants and the contour must be valid at the chosen scaling. No effective start for the first finite block follows from an asymptotic gain.|
|345|[Common inverse](ConformalReview134.md)|The distributional sign is valid on the plane punctured at the other lattice points. Restoring those points adds positive masses. The side jumps have the required strict sign. The extremum concerns the specified common inverse.|
|346|[Ambiguity test](CostReview134.md)|The perturbations must preserve the prescribed prefix and all the observation disks. The adverse polynomial examples in that comparison class do not solve the stationary equations.|
|347|[Alias charges](CostReview134.md)|Use a common angle when dividing by a determinant. Retain the positive all-angle bound if a group fails separation. The held polynomial still contributes after multiplication by the logarithmic factor.|
|348|[Optimized step](CostReview134.md)|A reset, an interior optimum and a cap can each occur. Test zero and equal endpoints separately. The piecewise formula concerns nonnegative deficits.|
|349|[Exact interval recurrence](CostReview134.md)|Maximize over vertices in squared deficits. The single shared value between consecutive edges must be the same in both terms. The two-state computation enforces this. Independence describes the supplied intervals, with physical correlations potentially shrinking the true maximum.|
|350|[Measured endpoints and group](CostReview134.md)|Full-precision and six-decimal data give different intermediate bounds. With the rounded endpoints, subtracting three equal allowances can lose the last claimed digit. The actual factor $1+r_{322}+r_{322}r_{320}$ recovers the strict $.19725$ and the single-step $.48272$ bounds. See [the exact proof](../lean/formal134/Margins134.lean).|

The new [rational checks](../computations/tubeaudit134.py) include the shifted delayed argument and the full predictor norm. Earlier files and transcripts are retained. The [summary of corrections](../paper/Notes134.tex) records the dependencies in the manuscript.

## What the new results do

* **351–354.** The two [shorter terminal charts](../paper/Compact134.tex) retain both signed and unsigned alternatives. The upper transfer surcharge is below $4.852$ after multiplying by the current index. Using exponent 5 saves a factor greater than $2\cdot10^{21}$ in the required terminal accuracy for the jet solver. Small total residual and [constant terms in a bidisk](../paper/Guard134.tex) suffice for the upper branch check. The scalar worker still checks the stronger guards. The new argument is available to a jet implementation.
* **355–356.** The [scalar solver](../paper/Scheme134.tex) uses evaluations of one finite branch and conjugation. Extending the initial signed spatial data gives the [degree-4001 certificate](../paper/Seed134.tex) and a stronger intermediate one. The cost of recovering high coefficients and the price of replacing the infinite trajectory are distinct. A relatively loose pointwise residual at a single sample can dominate a mean. All raw tests precede the transform.
* **357.** The [measured sign theorem](../paper/Observed134.tex) uses a complete new 489-node grid. The first still open value for this calculation is $X_{371}$. The measured differences also imply separate lower bounds for the continued trial at **every** admissible cut, with the original prediction factors. This step uses the true lower jets in the comparison proof. They are unnecessary as numerical inputs to the full finite solver.
* **358–361.** The [exact signed translation formula](../paper/Translation134.tex) includes simultaneous attainment along a finite path. It separates the effect of upward changes in the error from a charge for a constant displacement. The [overlapping test](../paper/Rolling134.tex) has sharp uniform budget $4095/4097$ for the indicated class, versus $4095/8192$ on fixed disjoint doubling blocks. These are different families of tests. A queue of two ordered stacks evaluates every independent interval window in linear arithmetic work. The continuous construction proving sharpness need not be a physical stationary sequence.
* **362–363.** The [strict comparison and cutoff](../paper/cutoff134.tex) give $3.994801980321<d_*<3.994801980323$ for positive exponential rate in this particular circular common-inverse method. No effective starting index or universal obstruction to other methods follows.
* **364.** The [exact shortest window](../paper/Shortcut134.tex) reduces the product comparison to $2j\le k+12$. The resulting robust test includes the sharp maximum of the weight sum and a restart after the verified signs. It is an explicit sufficient condition on the remaining physical data.

## What would settle the question

The sign at 229 fixes the earliest possible onset. To prove permanent onset at 230, one must still control every remaining index. A complete order-543 enclosure would settle the first doubling block if it passes the stated tests. To finish the problem, use a uniform stationary estimate for the later shortest windows through the eventual [cutoff](../paper/Restart130.tex), or another argument controlling those coefficients. Merely reducing the remote terminal error, or setting the unknown fold correction to zero, would leave that gap in place.
