# Which width should the filter use?

The clipping equality compares optimal values. The noise cost of a proposed set of taps must still be evaluated at the true width \(D=2A\). On a finite record write \(J_D(x)=J_0(x)+D P(x)\) where \(P(x)\) is total negative tap mass. A strict gap at larger width \(d>D\) implies for every minimizing array at \(D\) that
\[
 C_d-C_D\le J_d(x)-J_D(x)=(d-D)P(x).
\]
In particular both equal-mass examples in Section 3 force negative taps at the indicated smaller width. For the first of these, \(P(x)>1.9\cdot10^{-13}\), since \(d-D<0.0000105\). No finite-precision design conclusion is inferred from that small lower bound.

In the opposite direction, if \(C_c=C_D\) with \(0\le c<D\), a minimizer at \(D\) has \(P=0\) and also minimizes at \(c\). This follows by pricing it at \(c\). If the value stays constant above \(c\), the equality at \(c\) alone does not justify using every minimizer at \(c\) for a larger width.

**Strict bounds and the endpoint.** For the nonincreasing class at \(c=d_*\) and the tapered class at \(c=3/2000\), the proofs supply a maximizing signal with all samples strictly above \(-c\) at width \(c\). Against any minimizing kernel at \(c\), equality in the weak dual bound forces every negative tap to see a sample exactly equal to \(-c\), which is impossible. Thus all minimizers at these sufficient positive cutoffs have nonnegative taps. They remain optimal at larger widths. This argument also covers the old \(1/625\) tapered cutoff. At zero width the strictness test is unavailable. When \(C_D=C_0\) for all widths, taking a minimizer at a positive width nonetheless gives a nonnegative minimizer at zero.

**What the examples distinguish.** The family in Section 2 is on four cells. The gap can come from the last eligible knot, where the taper proof has no second full cell available for an untapered restriction. The necessary moment drop in Section 4 can be tested directly from density moments without finding minimizing heights. It does not suffice to infer that a negative tap occurs. The optimal universal tapered width and the optimal half-line width for mixtures remain open.
