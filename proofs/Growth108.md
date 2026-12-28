# A failed sign test at order 76

The physical coefficients come from a limit of finite fold computations. Neither of the runs below encloses that limit. The sign failure is an observed disagreement between two finite proposals. It cannot count as an exception to a sign rule for the true series.

## Reproduction

Run [Depth108.py](../computations/Depth108.py) with Python 3.12, python-flint 0.9.0 and a fresh output directory from the [computations directory](../computations/README.md). The existing [transcript](../computations/Depth108.log) and saved coefficients at lengths [720](../computations/trial108/coeff108-720.txt) and [1150](../computations/trial108/coeff108-1150.txt) use the same jet of degree 205, mesh order 76 and precision 1,620 bits. The stored decimals have 105 significant digits each. Run [compare108.py](../computations/compare108.py) with the new directory, or with no argument for the stored results. The [comparison log](../computations/compare108.log) uses differences divided by the larger magnitude. The automated replay checks this comparison on the stored values. Regenerating the large jets is a separate slow operation.

The rate value used for the analytic change of variable was evaluated at the midpoint of the stationary parameter, then recentered. We used the normalization from [Normalized107.py](../computations/Normalized107.py) and the recurrence from [fold105.py](../computations/fold105.py). The discrepancy of the proposed constant from its exact value one half was about \(1.72\cdot10^{-487}\). This checks only one normalization. The two runs share the same jet, setup and Newton implementation. The computation repeatedly drops interval radii. Its internal stopping tests, terminal truncation and finite output precision have no collective error certificate.

## What survives changing the terminal length

| Order | Original relative spread | After mapping the negative cut | After mapping two cuts |
|---:|---:|---:|---:|
| 60 | 4.39e-32 | 1.17e-22 | 8.49e-14 |
| 64 | 2.78e-24 | 5.65e-14 | 8.17e-5 |
| 68 | 5.98e-16 | 5.91e-5 | about 1 |
| 70 | 5.47e-12 | .555 | about 1 |
| 72 | 4.19e-8 | about 1 | about 1 |
| 74 | 2.76e-4 | about 1 | about 1 |
| 76 | 1.579 | about 1 | about 1 |

The original coefficients have \((-1)^j B_j<0\) from 3 through 75 in both runs. At 76 the shorter proposal gives \(+1.84263618\cdot10^{48}\), the longer one \(-3.18103870\cdot10^{48}\). At order 60 the two longer proposals even agree on the one-cut value to roughly 22 relative decimal places, while the older normalized run at length 510 in [Growth107.md](Growth107.md) was far away. Agreement between these two proposals is still not an error bound.

For the first change of variable use \(\epsilon=4Rz/(1-z)^2\), with \(R\simeq.202895118378\). For the second use the function analytic_change in [ReadGrowth107.py](../computations/ReadGrowth107.py) with the positive branch value .9. These changes are locally invertible, hence preserve the yes-or-no question of ordinary convergence. They amplify unresolved errors in the available finite data. An apparent factorial tail, radius or pole location inferred from those unstable orders would be unreliable.

## Decision still needed

The analytic reconstruction in Sections 481–484 is independent of these data. The uniform lower bound in Sections 501–502 uses a different admissible function for each order. It concerns the measurement class. No sampled coefficient in this report has been proved to satisfy a lower growth bound on an infinite subsequence.
