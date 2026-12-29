# Reproducing the stationary calculations

[Results and cautions](Checks134.md) · [Scalar proof](../paper/Scheme134.tex) · [Shorter charts](../paper/Seed134.tex) · [Signs](../paper/Observed134.tex) · [Formal arithmetic](../lean/README.md)

## Distinguish the experiments

A spatial degree specifies the terminal polynomial. A mesh order $k$ specifies a coefficient of the stationary output. A verified path is one value of that output. Neither the degree of the polynomial nor the accuracy of a single value determines the sign of a coefficient.

| Dataset | Radius | Spatial degree | Fourier size | Distinct representatives | Use |
|---|---:|---:|---:|---:|---|
|[Earlier measurements](../computations/circle133/runs.jsonl)|.0000059|2001|429|215|Comparison through $X_{323}$|
|[Intermediate measurements](../computations/circle134/runs.jsonl)|.0000059|2351|489|245|Orders 270–369 inclusive|
|[Full-order working set](../computations/block134/runs.jsonl)|.0000059|4001|744|7 of 373|Only partial. These seven can be reused together|
|[First three samples](../computations/fast134/runs.jsonl)|.0000059|4001|744|3|Already included in the seven|
|[Longer terminal](../computations/pilot134/runs.jsonl)|.0000059|4401|744|3|Comparison of methods|
|[Original terminal](../computations/deep134/runs.jsonl)|.0000059|6751|2048|2 valid of 3 attempted|Real comparisons only. Exclude index 512|

The original degree-6751 calculation passed both real samples. The two stored coordinates agree exactly across all three degrees at both real angles. The degree-6751 complex control at index 512 stopped after the raw stage. Its [incomplete record](../computations/deep134/) must fail the strict reader, as required by the [pilot checks](../computations/pilots134.py). No result uses its unfinished position.

The shorter two degrees also produced exactly the same dyadic value at the quarter-turn sample. The terminal length, precision and composition algorithm all changed. The [comparisons](../computations/pilots134.log) provide no controlled timing benchmark. For the direct binomial composition the number of inner iterations per path is exactly $2000^2$ instead of $3375^2$ if the same method were used at degree 6751.

## Which numerical premises are checked

The two [shorter](../computations/middle134.py) and [full-order](../computations/fast543.py) workers lift the selected parameters using [the branch calculation](../computations/branch120.py), compute both spatial fields via [online convolution](../computations/nodes120.py), and compose by [the binomial recurrence](../computations/triangle122.py). For degree $i$ each successive even increment multiplies the coefficient by
$$
  -\frac{W^2}{h}\frac{\beta i+l-1}{l}\quad(l=1,2,\ldots).
$$
This is the Taylor expansion of the same binomial power used by the other composition method. The branch checks select the scale. At a real sample the exact value is real by conjugacy and uniqueness. A projection to the real line is used only with that identification.

The proposal uses the input series in [jets118.gz](../computations/jets118.gz) and the solver in [station121.py](../computations/station121.py). A single elimination [sweep](../computations/fast122.py) updates ordinary sites and the two coupled fold variables. For 2351 the last proposal uses 1625 decimal digits and the residual pass 1685. For 4001 these are 2345 and 2410. The coefficient work uses more digits. These numbers describe the implementation. Convergence of Newton iteration is unnecessary if the final candidate can be verified directly.

The final pass recomputes the terminal at the proposed position and checks its enclosure, the delayed and ordinary equations, the two raw fold equations, exactness of midpoints and tube membership. It retains 20,999 ordinary tests and a fold test as maxima and a separate terminal upper price. There are 5,145,000 such site pairs in the intermediate ensemble. The logs preserve bounds, exact position coordinates and exit status. They do not store every path state. Reconstructing all the individual rows requires running the workers. A transfer from these observations to a physical sign assumes correct outward evaluation and the analytic and branch premises in [Section 887](../paper/Notes133.tex).

[The reader](../computations/docket134.py) requires the complete index set, exact file set, UTC chronology, hashes, precision, dyadics, component bounds, distinct positions and valid completion markers. It tests seven alterations per path and two wrong degree readings. The price is $23900000000 R+11500000 T+4F$, for ordinary, terminal and fold inputs respectively. The mean uses weights one at real positions and two elsewhere. It enters only after pointwise checks.

## Reading and checking signs

The [interval calculation](../computations/read135.py) uses the negative Fourier phase. It intersects the logarithm-weighted transform with a cyclic convolution of the raw transform. The held polynomial, alias tails, gauge, residual price and spatial approximation have distinct allowances. The [observed intervals](../computations/read135.log) for $X_n$ are scaled by $10^8$, with both endpoints rounded outward. A lower bound on $G_k$ uses the **positive** correction of the gauge, without subtracting its upper bound. For the fixed-factor difference the same parity constant occurs on both terms. The independent boxes and overlapping windows use the conservative lower endpoints for $G_k/c_k$. At the next slot the nominal term and measurement cost are diagnostic only.

The [Gaussian integer projection](../computations/integer134.py) independently parses the dyadics and checks the trigonometric proposal by an integer power residual and location. The root-power and Horner argument is in Section 941. Multiplication floors each component, including negative entries. The final signed dot products use exact integers. [Agreement tests](../computations/agreement134.log) compare each sum with the ball calculation, check all overlaps with the prior edition, and exercise both real frequencies of an even transform. The additional manufactured polynomial tests all 274 full-order outputs, including a negative last score. Synthetic tests never enter a trajectory ledger.

## A numerical target for the next sign

At $k=370$ the corrected nominal position term is between 6.74201689 and 6.74201690. Its measurement allowance lies between 27.99524683 and 27.99524684. See [§963](../paper/Erratum135.tex). This allowance is an upper error budget, not an observed error of that size. A new enclosure $X_{371}>0$ would extend the head. To preserve the stronger zero-deficit property at that slot it suffices to prove
$$
  X_{371}>1.000001\frac{369\cdot368}{226\cdot227},
$$
whose right side is below 2.64692. For a strictly positive original difference use $r=349/373$ and $X_{369}\le17.87581622$. It suffices to prove
$$
 X_{371}>\frac{369\cdot368}{226\cdot227}
 \left((1-r)1.000001+r\frac{226\cdot227}{367\cdot366}17.87581622\right).
$$
The right side is below 17.07899. Here the predecessor is $X_{369}$ on the same parity. Neither target is an observed bound on $X_{371}$. The remaining transitions in the first block number 174. Later blocks still require control through the cutoff.

## Replaying this package

The new computation was checked with Python 3.12.14, python-flint 0.9.0 and mpmath 1.4.1. Keep assertions enabled and use the inherited dependencies for older checks. From the computations directory the following commands verify the retained experiments without launching any new trajectory.

~~~text
python -B docket134.py
python -B read135.py
python -B pilots134.py
python -B agreement134.py
python -B check_all.py
~~~

The [Lean instructions](../lean/README.md) explain the separate kernel checks.

The 744-node grid requires 373 representatives after conjugacy. At degree 4001, the remaining 366 must use the same degree, terminal, branch, radius and validation protocol as the seven included here. The first three already belong to the seven. The degree-4401 observations and the two real controls at degree 6751 cannot fill any missing index. No partial grid supplies a Fourier certificate.
