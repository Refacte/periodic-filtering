# Audit of Theorem 357 and the next sign

[Source with the original diagnostics](../paper/Observed134.tex) · [Correction](../paper/Erratum135.tex) · [Opposite signs in the disk model](../paper/Ambiguity135.tex) · [Prior numerical assumptions](Solver134.md)

The conditional theorem survives. There was one definite scaling error after its proof, also present in the original numerical target paragraph of Solver134.md. Both the [revised §940](../paper/Observed134.tex) and the [solver guide](Solver134.md) now use the corrected value. All statements here concern the archived inputs and their stated analytic and execution premises. No trajectory was regenerated for this audit. In particular the proof of existence of a physical analytic solution and the correctness of every archived residual operation are external to these checks.

## Line review of Observed134.tex

**4–7.** Section 887 supplies the branch, coefficient and numerical assumptions. At the fixed radius $59/10^7$, degree 2351 is a spatial terminal and 489 the number of roots. There are $1+2(244)=489$ nodes by reality, with one positive real node and no negative real node. Only [circle134](../computations/circle134/runs.jsonl) enters the transform. Neither the comparison of intervals with the older grid nor the shared real angle with the higher-degree pilots is an identification of finite solutions.

**9–15.** The index conversion is $X_{k+1}=(k-1)(k-2)G_k/(226\cdot227)$. The new sweep covers exactly $271\le n\le370$. The older computation supplies $X_{229}<-4.30$ and the positive portion up to the overlap. If every entry from 371 on is positive, then positivity from 230 follows. Otherwise any least permanent index is at least 372. The argument does not infer the existence of such an index from a finite prefix.

**16–24.** $N=M$ here denotes a spatial cut at 21000. This use of $N$ is distinct from its use as the Fourier length. The continued trial has the exact lower jets, the chart coefficient in the target slot at and above that cut, and the regular continuation in that slot below the cut. Thus Section 896 applies with no need to default the earlier trial slots to the spatial chart. Quantification over all $m$ leaves the order range finite. Each parity needs its own predecessor, supplied by $k=270,271$. The independent variations refer to the boxes in the fixed range. No arbitrary choice of a new $c_k$ differing from $c_{k-2}$ is needed for the displayed margin.

**26–28.** The reader checks successful status, UTC order within each row, file set, hashes, index coverage, dyadic positions and each bound before averaging. The exact rational price for each row is
$$
 E_i=23900000000 R_i+11500000 T_i+4 F_i .
$$
The order of the three terminal log lines is terminal, ordinary, fold, so a transposition of the first two prices would invalidate the estimate. The terminal is recomputed at the actual proposed position by the proof pass in [middle134.py](../computations/middle134.py), using [station121.py](../computations/station121.py). For this degree the omitted term in its terminal evaluator is zero because the finite model ends there. Spatial replacement is paid separately. In the fresh pass of [fast122.py](../computations/fast122.py), the first site encountered is $M$ and initializes the delayed state. The $M-1$ other sites each give one ordinary test, then comes one fold test. The wrappers record their maxima separately. The guard reduces local precision but the next iteration resets it, including once before the fold. The recorded mean is $5.06522806\ldots\,10^{-1615}$. The peak is $8.88044640\ldots\,10^{-1615}$. The mean uses weights 1 and 2 and denominator 489, without a probabilistic gain. These logs do not store every internal state, so agreement of several readers is not an independent residual replay.

**29–31.** The interpolation part in [read135.py](../computations/read135.py) uses the negative Fourier phase. Its first transform evaluates $-\log(1-z)/(2z)$ on the exact dyadic position data. The alternative cyclic convolution uses real coefficients $\rho^j/(2j+2)$ and the raw transform at $k-j\bmod489$. The raw transform is bounded in modulus by two, so the geometric tail $\rho^{330}/(1-\rho)$ suffices. Intersecting the two outward intervals is valid. The raw readout includes the held polynomial. Its higher aliases are charged separately from the three stripped disks. Dividing the final Fourier coefficient by $\rho^k$ and multiplying by $(-1)^kW_k$ restores the orientation and scale. The gauge lies in a one-sided positive interval. At $k=369$ the three largest charges in $G$ are less than .000003857 for spatial replacement, .00003085 for the three aliases and .003088 for measurements. The theorem's coarser .00614 bound uses a larger mean allowance.

**32–47.** Endpoints are floors and ceilings at scale $10^8$ after converting to $X$. The six displayed rows match. All 100 endpoint pairs are unchanged from [read134.log](../computations/read134.log). The overlap is $323-271+1=53$. The historical comparison with the older rounded endpoint list uses a factor of 100 for the old scale. Intersection is a consistency check and no margin below assumes a smaller box.

**53–57.** For the lower endpoints $l_k$ and upper endpoints $u_k$ in $G$ units, the numbers $l_k-r_k u_{k-2}$ are positive at all 98 transitions. Thus a common divisor $1.000001$ gives the lower margin
$$
 (l_k-r_k u_{k-2})/1.000001-1+r_k.
$$
Dividing the upper term by a separate denominator can lose unnecessary margin. [audit357.py](../computations/audit357.py) recomputes the two minima exactly over the logged integers. Their floors at scale $10^8$ are 678092765 for the normalized lower score and 28848543 for the fixed difference. Both occur at 369.

**58–74.** With $a_m=2450/(4096m)$ and the wall of Section 929,
$$
 V_{m,k}=9m^{3/2}W_k a_m^{-k}\cdot .2m
 (1.155/(d\sqrt m))^{L+1}.
$$
The exponent of $m$ equals $k+5/2-(L+1)/2<0$. The successive-order ratio is $A/(k a_M)>1$. Also $2/(1-.002161)<2.006$ and $\sqrt{21000}<145$. The exact arithmetic check uses a Machin bound for $A=2\pi^2$, $d=.03076,.02462$ respectively, and gives upper bounds $2.340870\cdot10^{-9}$ and $6.091\cdot10^{-36}$. These cover the continued finite difference and the weighted response at all cuts by Section 896. Only the first can be applied to a measured signed margin here. Subtracting it leaves more than .288484. Both parity costs vanish since the initial slots are above one and all measured differences are positive.

**76–86.** The recurrence is $W_{k+1}/W_k=A/k$. The historical diagnostic uses $A/370$ after order 369. The printed nominal interval at 370 misses the true center. The inequality on the price, greater than 27.91, remains true. The corrected center without gauge is $6.7420168987912\ldots$, and the corrected measurement price is $27.995246830179\ldots$. In [read135.py](../computations/read135.py) the weight is formed afresh and compared to the correct recurrence. [audit357.py](../computations/audit357.py) also bounds the corrected center by a direct Gaussian integer projection with a rational Machin bracket. In the two reader logs the only changed line is this diagnostic. There are $543-369=174$ transitions left in the first block. The even 744-root certificate needs 373 representatives, including both real roots.

**91–108.** The common unit $1/Q$ for $Q=2^{5600}$ accommodates every stored dyadic position. A rounded Gaussian product incurs less than $2/Q$ in modulus, including negative components by flooring. For $h\le489$, $(1+3/Q)^h<2$. Hence the accumulated power error is at most $2\cdot489\cdot2/Q$. Adding the final residual $10^4/Q$ gives less than $12000/Q$. The radial error is bounded by the same number since $|r-1|\le|r^{489}-1|$ for $r\ge0$. Projection of the power to the unit circle doubles the error at most. Dividing the resulting arc error by 489 gives a root of unity within $10^5/Q$. The first-quadrant rectangle picks exponent one, since exponent zero has zero imaginary part and the next positive angle already has sine above .025. Another telescoping bound, $2\cdot489(10^5+2)/Q<2^{27}/Q$, covers every stored power.

**110–118.** The logarithmic Horner tail at the exact mesh costs less than $2\rho^{340}<1/Q$. For either mesh argument, $|z|<10^{-5}$ gives polynomial and derivative bounds below one from the geometric series. The induced input error is at most $(\rho 2^{27}+2)/Q$ and each of 340 stages costs at most $3/Q$ before damping. This is well inside $2^{32}/Q$. Each raw position has magnitude below two. A final floor, multiplication by the approximate phase of modulus below two and the corresponding phase error together stay below $2^{40}/Q<10^{-1660}$. The dot products use conjugate phases and count the zero node once.

**120–end.** The independent product bound gives a reserve above one even after .011 loss. The stronger $6.7809$ bound and difference margin come from the outward endpoint argument. The coarser Gaussian threshold $6.78-.011$ alone cannot imply them. Input formation, summation, endpoint algebra, physical analytic premises and numerical execution are distinct verification layers.

## What additional computation would buy

[targets135.py](../computations/targets135.py) evaluates the prospective order-370 formulas separately. Applying the same walls and angular caps at this one additional order gives .005557 as an alias allowance, .007244 for spatial replacement and below $10^{-2000}$ for the held term. Here $370<489$, the chart-wall power still decreases and the spare-power and derivative tests were already made through order 543. This extends a budget calculation, without extending the measured sign theorem.

At a future verified center at least 6.74201689, the sufficient weighted mean prices are as follows, in units of $10^{-1615}$. The last column is a planning calculation with the current center fixed at its lower endpoint and the selected prices reduced to zero. It sorts the individual prices after multiplying by their conjugacy weights and leaves all other prices untouched.

| Target at $k=370$ | Sufficient mean | Minimum representatives repriced in this model |
|---|---:|---:|
| Strict positive sign | 1.2175 | 165 |
| Normalized score above one | 1.0365 | 175 |
| Positive original difference | .05008 | 241 |

For the last line use $r=349/373$, the previous upper endpoint $X_{369}=17.87581622$, and threshold
$(1-r)1.000001+r(226\cdot227)17.87581622/(367\cdot366)$ in $G$. The count gives no universal lower bound on any solver. A recomputation can change the center, and a proof using correlations can change the price. The result explains why isolated upgrades are unlikely to finish the old-grid symmetric test. A full solve at the higher order has greater reach.

## Checking the new information bound

[ambiguity135.py](../computations/ambiguity135.py) pins the three ledger digests and held polynomial, decodes the exact proposed positions and uses outward arithmetic. The coordinates are $x=\epsilon/\rho$. The interpolant $C$ uses the stripped observations, so restoration at order 370 is by the actual Taylor coefficient of the held term, with no held aliases. On 429 roots the program folds the 489 coefficients modulo 429 and conjugates the negative-phase DFT, valid because the coefficients are real. The largest relative error there is below .020. The comparison constraints at 744 roots impose exact equality at the twelve proposed values. The rational prices on both completed grids include all real endpoints and conjugate pairs.

The 12-by-12 interpolation kernel is a Gram matrix of 459 frequencies. The first twelve give an invertible Vandermonde submatrix. Thus the exact linear system has a unique solution independently of the ball calculation. Conjugation and reversing indices preserve that solution. The explicit perturbation vanishes at the eight roots of unity and the two shifted pairs without changing any degree below 370. Its coefficient at 370 is exactly 2.30. The largest degrees 829 and 814 follow respectively from $371+458$ and $370+37(8+2+2)$. The absolute Taylor sum on the first comparison disk is sufficient. The other two summands in the three-disk model may be taken to vanish.

The synthetic observations do not make the physical sign indeterminate. The measured degrees are different and each has its own exact stationary solution. The polynomials exhibit ambiguity for a specified interpolation problem, even with the prefix of its interpolant fixed. A sharper argument needs information absent from that class, such as a signed relation among the residuals or additional validated trajectories.

## Reproduction

Use the dependencies of [Solver134.md](Solver134.md) with assertions enabled. The rational audit reads both stored logs. None of these commands starts a stationary solve.

~~~text
python -B read135.py
python -B audit357.py
python -B ambiguity135.py
python -B targets135.py
~~~
