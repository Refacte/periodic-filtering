# A uniform bound on the remote physical response

[Paper, Sections 874–879](../paper/Uniform132.tex) · [Signed weights](../paper/Response132.tex) · [Constant tests](../computations/uniform132.py) · [Fixed-degree comparison](TrialReview132.md) · [Previous growing chart](Regular-review106.md)

The new result estimates the actual induced input at large sites. There are three distinct bounds here. The adjoint has a sharp operator norm on all inputs measured in one signed norm. On the specific physical trajectory, the input from sites at least six times the order has exponentially small norm as the order grows. A finite set of earlier sites can still generate a large signed sum. The first two bounds alone impose no smallness condition on that set.

## Boundary inversion, including the singular row

With the notation of Section 874 one must use the current inverse before the equilibrium basis change. At degree j this gives a diagonal matrix on the shifted whole chart, with the same basis at every spatial degree for fixed h. The coefficient g is divided by the square root of its own factorial. No higher-degree terms enter the recurrence. The delayed physical functions enter with the signs of the residual. Thus the eigenvalues are those of the delayed derivative after current inversion in [Chart102](Chart102.md). In particular the slow exponential is governed by j−1, the fast one by j+1.

The small positive starting radius on the larger parameter disks follows directly by the Section 421 induction. On all large boundary circles the slow factor in the inverted pencil is bounded away from zero. Its limiting phases trace compact sets with logarithms of modulus π/2, separated from the even and odd resonances. On the interior, the odd resonance at zero is removable in the **solution**, by Section 420. The finite initial circles may be reduced by choosing the common cap δ small. The supremum of a lower coefficient on the current circle is controlled on its own larger disk. Cauchy on a spatial circle of radius c divided by √j gives a fixed exponential bound on the normalized coefficient at gap j−i. Choose a geometric majorant with large base D. Then off-diagonal terms and nonlinear terms cost O(1/D) of the row budget, using the inverse square roots of the multinomials as in Section 421. Finitely many small degrees can be included by increasing D. This reestablishes the starting radius before the bootstrap.

At a fixed row j the multiplier series is the inverse of
\[
 I+\Lambda z^j e^{-w/2}.
\]
On the angle circle only, its slow zeros occur at
\[
 w=-(j-1)h+\begin{cases}
 4\pi i l,&j\text{ odd},\\
 2\pi i(2l+1),&j\text{ even}.
 \end{cases}
\]
Consequently the minimum modulus over that circle is π(1−1/j) for odd j and π(1+1/j) for even j. This excludes every fixed R below π once j is sufficiently large. The fast product has limiting modulus at most \(\exp(-4\alpha(0)+\pi)<.52\) on the closed w-disk of radius R. Inverse bounds are uniform by compactness in the angle and parity. There is no assertion of holomorphic h-dependence of the inverse throughout the circle. For odd j its constant coefficient has a pole at zero.

Multiply the actual lower equations at the same h. For gap 2p from column i to row j, the leading term is
\[
 B_p+\sum_{l=0}^p B_l\Lambda z^j\,(-1/2)^{p-l}/(p-l)! .
\]
At p=0 this equals I exactly. For p>0 it vanishes. The omitted errors tend to zero for fixed p uniformly on the boundary, since \(|h|=\pi/j\) and \(z^{i-j}=e^{ph}\). At the farthest columns the term from row 1 may be missing because that row is never used. They still obey the geometric majorant in the paper. They do not affect the late-column limit. The maximum principle is applied only to the analytic coefficient after this cancellation.

For fixed t below √π, choose \(t^2<R<\pi\). After multiplication by \(t^{2p}\) the dominator is a convolution of geometric sequences with ratios \(t^2/R\) and \(\mathrm e t^2/16\), each less than one. Thus the weighted column sums of off-diagonal entries tend to zero. Bounding the absolute entries before the cancellation would fail for t=1.77. For the nonlinear terms first sum over the inverse row shifts. The output factor is bounded by \(C_R/(1-t^2/R)\). Each input uses all lower degree disks and the shifted chart coefficients, as in (13) in the previous review. Designating any largest input, including ties, only overcounts positive terms. The unweighted contribution from rows below the inversion threshold is bounded, because these rows are finite in number. The two small coefficients of the partial sum \(A_n\) can therefore be absorbed independently of n. At t=√π the slow circles approach a singularity of the preconditioner. No endpoint convergence is deduced.

## Uniform tube on the new disks

Use the fixed critical frame of Sections 402 and 423. On \(|Z|\le.14/(n+1)\) and at distant sites \(i\le n+1\), the clock proof of Section 878 applies on a fixed position disk, with the \(O((1+\log i)/i)\) error uniform. For example on a ball of radius \(C\log i\) about \(p_0\), the logarithm is analytic, the correction in the clock fixed point is \(O(\log i)\) and its derivative is \(O(1/i)\). This follows from \(|p_0|\asymp i,\ |h|=O(1/i)\), also at h=0 by removal. Uniqueness on the large branch identifies consecutive arguments by the shift.

Choose a fixed degree L. In the frame of Section 422 the row norm at an implicit regular step on a tube \(i^{-d}\) about the fixed chart is at most \(1+C/i\) for large i, with C chosen **before** L and d. To see the quantifiers, take d at least 4, L at least 10. The equilibrium and critical linear and quadratic terms agree for all such L. The constant part differs from its critical value by \(O(|h|)\), the first linear row vanishes at zero mesh, the second row has a strict gap, and the remaining \(O_L(i^{-3/2})\) is below \(1/i\) after increasing the first site depending on L. The regular inverse is bounded by continuity near equilibrium and the frame changes are bounded. The same argument holds on segments of delayed states and during local inversion since the implicit map is analytic in a common neighborhood of equilibrium and the free defect is \(O_L(i^{-(L+1)/2})\). Take an integer \(d>C+3\) and then \(L>2d+4\). In tube units the homogeneous gain is at most
\[
 (1+C/i)(1+1/i)^{-d}=1-(d-C)/i+O_d(i^{-2})
\]
and the free cost is \(o(i^{-1})\). This proves invariance. A terminal of degree 3n differs from the fixed chart by \(O_L(n^{-(L+1)/2})\) as a consequence of the same geometric estimate as for the chart itself, removing the fixed prefix first. This puts the terminal inside the tube. Constants here do not depend on k. Products down to any sufficiently late seed cost \(O(n^{C'})\) with fixed \(C'\).

The coefficientwise identification with the selected orbit can be made separately for each prescribed k. At cutoff n compare with any sufficiently large fixed degree \(L'>2(k+C'+2)\) also larger than L. Both lie in the tube. On the shrinking disks the discrepancy transported to a fixed site and extracted at order k tends to zero. The fixed degree construction selects the physical orbit by [TrialReview132](TrialReview132.md). This identification does not use k-dependent constants in the uniform estimate. The uniform estimate sums differences of successive growing terminals alone.

## Which inputs are being bounded

For the single-coefficient representation at order k use exact lower coefficients. At site j use the kth coefficient of the local degree-3j chart on the prescribed clock as the trial coefficient. This choice has an exponentially small tail even at fixed k, and satisfies the boundary hypothesis of Section 872. The position polynomial differs from its constant by \(O(1/n)\) on every disk used for \(n\ge6k\). This uses the boundedness of the exact factorially normalized position coefficients, which follows from the existing asymptotic expansion independently of finite signs, and the single ratio prediction at k. The argument does not use convergence of the physical series. It gives an absolute estimate for the compensated scalar tail, so in particular any signed sum over these remote sites is controlled. For the alternate finite solve the position is a free variable in a fixed disk and no lower coefficients are supplied to the calculation.

A sharper numerical constant for the remote estimate requires uniform finite bounds for the chart bootstrap, branch entry, derivative and initial segments. The section with explicit radii through k=308 has its own proof, independent of the limit here.

## Sampling statement

The last two results on this route are given in [Sections 880–882](../paper/Evidence132.tex). For the minimax statement, arbitrary deterministic angles at a common radius are allowed, and the analytic inputs form the complex unit ball. The lower bound follows by the transcript of zero readings. The upper bound uses a scaled average of the regularly spaced samples. Both bounds count information to estimate a single coefficient. The block application uses a plain average for all requested coefficients on one grid and separately charges the infinite replacement. It imposes an absolute accuracy at each node. No lower time bound, finite-precision implementation of the growing-degree solver or novelty claim for the general recovery formula is implicit. For related historical use of Blaschke products see [Dyn, Micchelli and Rivlin](https://doi.org/10.1007/BF02576413).
