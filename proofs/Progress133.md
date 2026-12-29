# Evidence for the new signed range

This note covers the 429-point calculation. The later [489-point computation](Solver134.md) extends the sign range through $X_{370}$.

[Manuscript](../periodic-filtering.pdf) · [Audit](Checks133.md) · [Trajectory ledger](../computations/circle133/runs.jsonl) · [Scalar transform](../computations/read133.log) · [Independent transform](../computations/nextgrid133.log) · [Formal scope](../lean/README.md)

## Conclusions

Under the physical identification, chart and outward arithmetic assumptions of Sections 839 and 887, $X_{229}<0$ and $X_{230},\ldots,X_{323}>0$. Thus the least index of a permanent positive tail, if it exists, is either 230 or at least 325. The first unresolved sign is $X_{324}$. The data do not prove permanent onset at 230.

The earlier evidence ended at 308. The following enclosures from the new radius round the reported bounds outward.

| Index | Lower bound | Upper bound |
|---:|---:|---:|
|229|−8.60941|−4.30523|
|230|16.88195|18.72416|
|309|20.18364|20.18365|
|321|19.44485|19.44487|
|322|19.39108|19.39192|
|323|17.01314|21.66558|
|324|−23936|23974|

The fixed comparison gives a lower bound exceeding .482725 on every difference from 252 through 321. For 322 the old test gives only a lower bound near −.68449. It does not show an actual negative difference. Three consequences are separated in the manuscript.

* With the original ratios the combination of the steps at 318, 320 and 322 has lower bound .1972549 before the uniform scalar-tail allowance. The intermediate signs are independently known.
* Using the alternative factor one half **only at 322**, the new difference is greater than one. The trial uses the corresponding prediction for that slot. The bounds on finite signed sums at every cut and on the scalar tails are uniform over the stated measured range.
* Every normalized interval $G_k/c_k$ for $270\le k\le322$ is above seven. The optimized costs are zero throughout the tested part of the first block. [The two-state tester](../computations/boxes133.py) also takes intervals crossing the reserve. The example in Section 923 and the other artificial test cases are unit tests, not physical observations.

## How the measurements were made

The [ledger](../computations/circle133/runs.jsonl) covers all 215 representatives of the 429-point circle of radius .0000059. The real node appears once and all others appear in conjugate pairs. At each representative the terminal calculation includes 2001 spatial orders. The final proposed position is dyadic. The last proposal sweep used 1435 decimal digits and the subsequent residual verification used 1490. Every row, including the 27 flagged false in the earlier partition, contributes to the check of 4,515,000 site pairs.

[The evidence parser](../computations/evidence133.py) pins both worker sources, verifies indices and dyadics, checks the bounds as exact rationals and enforces full ledger coverage. It rejects 1,075 deliberately corrupted readings across the 215 records. There is no comparison of same-angle positions at different radii as if they had the same value. The [worker](../computations/refine133.py) supplies the new argument to the chart. The inherited setup takes the resulting parameter tuple. Its lower-precision data are proposals only.

The stripped price is $23900000000R_i+11500000T_i+4F_i$. Its mean is enclosed around $4.591944044\cdot10^{-1425}$. See [the raw checks](../computations/evidence133.log) and the direct arithmetic on the integer witnesses in [Measured133](../lean/arithmetic133/Measured133.lean). The [interval evaluator](../computations/read133.py) compares the direct phase transform, a cyclic convolution on the raw ordinates and a held-polynomial subtraction. All 96 slots including the unsuccessful last one pass the transform comparisons. A separate [Gaussian-integer evaluator](../computations/nextgrid133.py), on denominator $2^{5400}$, checks the root proposal by its power and location and reconstructs all 95 signed intervals inside the outward Lean input bounds. See [the integer proof](GridAudit133.md). The independent computation still uses the same observed data and analytic assumptions.

An initial extension of the readout by one additional slot hit equality in an auxiliary strict test at $2(324)1.5\cdot10^{10}/.81=1.2\cdot10^{13}$. The readout uses the larger proved whole-jet constant $2.1\cdot10^{13}$ of Section 894. The single-coefficient projection and all recorded measurements are unchanged. The entire check was repeated.

## What is needed at 324 and beyond

At $k=323$ the costs in $X_{324}$ are approximately 8.769 from terminal replacement, 5.379 from aliasing and 23939.99 from the recorded trajectory allowances. Holding the measured center and the other charges fixed, the sign alone needs a mean below approximately $9.5623\cdot10^{-1429}$. [The explicit pair](../computations/floor133.py) shows a stronger obstruction than an upper bound straddling zero. Two admitted polynomial perturbations with the **same interpolated coefficients through 322** give opposite nominal signs. This claim is only for the disk and observation constraints on the new grid. It supplies no counterexample on the selected stationary branch.

The optimized test needs $X_{324}>2.01478$ to give zero cost, using $c_{323}<1.000001$. The fixed comparison has sufficient threshold $18.33823$. For more than one sign, target a full stationary jet on the same 21000 sites with the degree-6751 spatial terminal. Use [the error test](ResidualAudit133.md) on the unrounded equations, propagating the two initial predecessors as well. Enclose the remaining 221 transitions on the first block with [the box recurrence](../paper/Boxes133.tex). A verified result on that block would still leave the subsequent blocks to control.

## Replay

Use the [numerical environment](../computations/README.md) with assertions enabled. Run these commands in the computations directory.

```text
python -B check_all.py evidence133 read133 witness133 sample133 nextgrid133 floor133 boxes133
python -B check_all.py sector133 reach133 finite133 residual133 alias133
python -B check_all.py
```

These checks reuse the stored measurements. Comparisons at different radii require separate physical computations. See the [formal replay guide](../lean/README.md) for the Lean checks.
