# A stationary test at order 273

[Manuscript](../periodic-filtering.pdf) · [Stationary reduction](../paper/Station130.tex) · [Block test](../paper/Restart130.tex) · [Detailed numerical audit](TransferReview130.md) · [Current checks](../computations/station130.log)

## Cost of the first unresolved sign on this grid

The first unresolved sign is still \(X_{273}\). A positive sign by itself would move the verified prefix one place. To make progress on the energy bound one wants a substantially better lower enclosure. The first block of Theorem 320 consists of \(272\le k<544\), corresponding to orders \(273,\ldots,544\). For each parity it permits total adverse debit \(4095/8192\). A bad value at the very first site can spend that entire allowance.

For even \(k=272\) the constant \(c\) of the reserve is exactly one, because \(m=k-1\) is odd. Put
\[
 z_{270}=\frac{226\cdot227 X_{271}}{269\cdot268}-1,\quad
 r=251/275,\quad a=\frac{271\cdot270}{226\cdot227},\quad E=4095/8192.
\]
The first debit vanishes if and only if \(X_{273}\ge a(1+r z_{270})\). Even allowing the entire block budget here requires \(X_{273}\ge a(1+r z_{270}-\sqrt{E(1-r^2)})\). The [previous enclosures](../computations/readout129.log) place the two thresholds inside \((22.6630,22.6644)\) and \((22.2510,22.2524)\), respectively. Thus the concrete target for a free first step is **\(X_{273}>22.665\)**. Failure to reach this target would not imply a negative coefficient.

On the known prefix the same calculation gives \(z_k-r_k z_{k-2}>.9757\) at all 19 slots from 252 to 270. The interval at 271 straddles zero, but both incoming values \(z_{270}\) and \(z_{271}\) are above 12. The proof starts from these two positive values and never charges the ambiguous incoming difference. These checks use [readout129](../computations/readout129.py). To reproduce them, the following code runs from the [computations directory](../computations/README.md).

~~~python
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    import readout129 as rd
B, z = rd.B, {}
for k in range(250,272):
    c = 1 + (2*rd.cut.K/rd.cut.b if k%2 else 0)
    z[k] = 226*227*rd.X[k+1]/((k-1)*(k-2)*c)-1
    if k >= 252:
        diff = z[k]-B(k-21)/(k+3)*z[k-2]
        if k <= 270:
            assert diff > B(".9757")
        else:
            assert diff.contains(0) and z[k] > 12
r, a, E = B(251)/275, B(271*270)/(226*227), B(4095)/8192
print(a*(1+r*z[270]), a*(1+r*z[270]-(E*(1-r*r)).sqrt()))
~~~

## Why the measured error dominates

The original [data](../computations/circle129/runs.jsonl) have 215 conjugacy representatives. This edition rechecks the evidence, the logs, the direct readout and an independent transform from the held polynomial. It does not regenerate the 215 trajectories. [The split calculation](../computations/transfer130.log) gives the following charges in units of \(X_{273}\).

| Contribution | Approximate magnitude |
| --- | ---: |
| Center | 24.09691 |
| Regular residual allowance | 1,686.97 |
| Terminal allowance | 45,636.79 |
| Fold allowance | 0.00000065 |
| Finite replacement | 0.00598212 |
| Auxiliary alias with the tighter original cap | 4.54304 |
| Auxiliary alias with the shorter auxiliary construction | 0.00007311 |

Use only one auxiliary line. With the shorter comparison and the recorded center, the local mean charge would have to be below \(5.58\cdot10^{-1212}\) for the earlier sufficient test of mere positivity. For the free step, \(3.29\cdot10^{-1213}\) suffices because the amplification is below \(4.312\cdot10^{1212}\). At that allowance the lower bound exceeds 22.67. Any new centers must be transformed afresh or charged for motion. The existing enclosure cannot do either job with these estimates. Theorem 315 shows near saturation in the measured disk class, and Theorem 316 quantifies a separate ambiguity for the angular class. Neither fixes the stationary solution by itself.

## Evaluation of the signed response

Theorems 312 and 320 give a test using the signed coefficients of the stationary response at a **prescribed position**. Form the residual and position derivative on the selected upper branch. Propagate the two regular columns together before taking absolute values. Solve the scalar center response, divide by the unit \(Q\) and test the adjacent coefficients with their true signs. Across blocks keep both previous coefficients. Where a cancellation estimate is available, enclose the combined linear functional at the two frequencies before using a triangle inequality. Keep separate error accounts for the terminal, regular and fold contributions. The existing pointwise magnitudes can hide an error over 60 in a single signed angular difference in the approximate path model.

An exact Taylor prefix in the algebraic induction is a specification. The grid yields intervals, so an actual numerical block proof needs a validated enclosure of the operator evaluated on a set containing that prefix. Replacing it by the sampled midpoint would invalidate the claimed double order. The 19 lower bounds above provide comparison values on the measured range. The new result avoids a simultaneous bound on all high derivatives. It supplies no efficiency bound for computing the entire sequence of blocks up to the large theoretical cutoff.

## Reproduction

With the project's Python dependencies, including python-flint 0.9.0 with FLINT 3.6.0, mpmath and SciPy, run the following with assertions enabled.

    python -B check_all.py transfer130 collar130 moment130 station130
    python -B check_all.py


The first command selects four computational records. The second checks the full public suite. The expensive trajectory commands are described in [the preceding calculation](Progress129.md). [Lean has separate instructions](../lean/README.md). The raw arithmetic and the analytic premises remain distinct.
