# High-order diagnostics and convergence

Run [deeper107.py](../computations/deeper107.py) with a new output directory, then run [ReadGrowth107.py](../computations/ReadGrowth107.py) with that directory. Use the same environment as [fold105.py](../computations/fold105.py) from the root of the working package. The file [comparison](../computations/Growth107.log) is a postprocessing of the saved 55-digit values, which may take much longer to regenerate than to read.

## What the experiment measures

The calculation uses the earlier midpoint recurrence at 2,150 bits, terminal degree 263, mesh orders through 85, and distances 337 and 476. Both runs use one common chart. The midpoint routine discards interval radii. No sign, radius or growth assertion has been certified by this experiment.

The first column corresponds to \(B_n\). The next two use \(\epsilon=4Rz/(1-z)^2\) and \(\epsilon=s z/(1-(2-s/U)z+z^2)\) respectively, where \(R=.202895118378\ldots\), \(s=4RU/(R+U)\) and \(U=.9\). The latter sends the endpoints \(z=-1,1\) to \(-R,U\). The value \(U\) is exploratory. The branch point \(-R\) has previously been established for the logarithmic series. Assuming it governs the regular series would beg the question. The second transformation is applied to rounded saved coefficients with 92 decimal digits of working precision. It is particularly sensitive to cancellation. The third and fourth diagnostic summaries concern the original series only.

If \(B_n\) were dominated in this range by a sole alternating square-root contribution \(C(-R)^{-n}n^{-3/2}(1+O(1/n))\) with a regular full correction expansion, the apparent exponent \(p_n=n(1+R B_n/B_{n-1})\) would tend to \(3/2\). The listed amplitude divides by the exact square-root coefficients with the observed sign. The data can test compatibility on a finite window but cannot exclude a smaller factorial correction.

For instance, one may add \(\sum_{n>85} n! A^{-n}\epsilon^n\) with any \(A>1.5567\) to a polynomial matching the observed prefix, without changing that prefix or contradicting the Borel-disk lower bound alone. This example distinguishes the estimates. No such construction has been shown to satisfy the physical equations. The fixed-position condition in Theorem 111 is therefore the relevant next issue.

## Scope of the computation

The calculation is shorter than the asymptotic prescription in Section 443. In particular terminal degree \(12n\) would be 1,020 at order 85, and the coefficient bound there still has an unknown prefactor. A longer run need not be more accurate at every degree when only the distance changes. The [earlier comparison](../computations/StressFold.log) used degree 171 and distances 122, 220, 335 and 510. The finite tests in [the public replay suite](../computations/Suite132.log) and the Lean checks do not certify the high-order diagnostics.


## What changed on increasing the terminal degree

For the original extraction the two length estimates have relative discrepancy \(1.46\times10^{-22}\) at order 50, \(1.46\times10^{-10}\) at order 60, and \(3.70\times10^{-4}\) at order 65. At 70 the discrepancy exceeds 99%. At 71 even the signs differ. The first departure from the proposed alternation occurs at 79 for distance 337 and 71 for distance 476. After the first substitution the two signs already differ at order 60. These figures do not support an inference of divergence. At orders 30, 40, 50 and 60 the paired apparent exponents agree at the displayed precision, rising from 1.4194 to 1.4615, compatible on that short range with a geometric square-root contribution.

## A diagnostic defect exposed by the stress test

The [normalization test](../computations/GaugeCheck107.py) fixes the trial chart calculation and changes only the input to the subsequent logarithm and substitution. In the previous exploratory program, the chart is built with the midpoint of the radius interval, but the logarithm and final composition use the full interval before discarding the resulting radii. A midpoint taken after a nonlinear interval operation need not equal that operation evaluated at the initial midpoint. This discrepancy is visible at the known constant term of the logarithmic normalization.

At each of 920, 1,300 and 2,150 bits the old proposal differs from the exact constant \(1/2\) by about \(-5.70\times10^{-83}\). When the radius is collapsed once at entry the discrepancies are of order \(10^{-277},10^{-391},10^{-647}\), respectively. See [the measured values](../computations/GaugeCheck107.log). This finding concerns the exploratory midpoint program only. The interval enclosure of the logarithmic coefficients and the independent second-order constant are separate arguments. In particular the midpoint change is not a way of validating an interval computation.

The [controlled repetition](../computations/Normalized107.py) uses the degree-171 setup of [StressFold.py](../computations/StressFold.py), the same four distances and the same 1,300-bit arithmetic, and changes only the handling of the initial proposal. See [the new output](../computations/Normalized107.log). The original files and their recorded tests have been preserved.

## Controlled comparison at order 60

| Distance | Earlier transformed coefficient | With consistent midpoint input | With consistent midpoint input, original coefficient |
|---|---:|---:|---:|
| 122 | \(2.1473\cdot10^{38}\) | \(2.1473\cdot10^{38}\) | \(3.9831\cdot10^{44}\) |
| 220 | \(9.0758\cdot10^{31}\) | \(9.0758\cdot10^{31}\) | \(4.3251\cdot10^{36}\) |
| 335 | \(2.3299\cdot10^{27}\) | \(2.3299\cdot10^{27}\) | \(-3.714907758531\cdot10^{37}\) |
| 510 | \(-3.2627\cdot10^{24}\) | \(2.6031\cdot10^{23}\) | \(-3.714997466608\cdot10^{37}\) |

At distance 510 this one change reverses the sign of the transformed coefficient. The two longest normalized runs agree on the original alternation from 3 to 60. The shorter two fail. The transformed coefficients at 335 and 510 still differ by nearly four orders of magnitude. The degree-263 run retained the original midpoint convention to expose the effect of increasing precision alone. Its unstable high orders cannot decide even a sign.

Theorem 116 explains why a small input discrepancy can matter. The actual perturbation of these proposals was not enclosed in the norm of that theorem, so it gives no error bar for this table. The most useful follow-up experiment would extract the omitted-displacement vector with an independently bounded terminal input error, varying the terminal degree and distance jointly. The computed values here do not establish a lower bound on an infinite sequence.
