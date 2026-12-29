# Stationary response and the first finite block

[Manuscript](../periodic-filtering.pdf) · [Computer checks](Progress133.md) · [Scope of Lean](../lean/README.md) · [Theorem inventory](../lean/StatementMap.csv)

The review below refers to the wording of Theorem 335 in version 3.0.0. The corrected hypothesis in [the present statement](../paper/Evidence132.tex) points to [§887](../paper/Notes133.tex).

The main question remains permanent positivity of the rescaled $X_n$ starting at 230. For an entry into this part of the paper read Sections 839, 855–857 and 872–873, then Sections 887–899. The new quantitative reduction replaces the first infinite trajectory by a finite problem at 21000 sites. It supplies an error test for that problem. It does not compute all its 543 orders.

## Line-by-line review of 324–335

The original sources are retained. [Section 887](../paper/Notes133.tex) records the corrected dependencies. The detailed reviews work through the original displays in order, with source line numbers and the quantities held fixed.

| Statements | Source of the review | What survives an attempted counterexample |
|---|---|---|
|324–325|[Stationary reduction and four-slot estimate](ResponseAudit133.md)|The center must agree through the half order, and the first residual has zero center derivative at the true fold. This kills the linear center error. Products vanish only in the specified quotient. The four-term estimate resets the predictor at every strip and uses positive multipliers, including for negative inputs.|
|326|[Critical transfer, starting row and tangent](ResponseAudit133.md)|The quoted coarse norm is insufficient to obtain 1.002 at the first site. The entrywise bound is sufficient. Even changing 1.002 to 1.003 retains the claimed 31-fold error. The alternating cubic correction in the denominator is essential.|
|327–328|[Telescope, normalization and boundary](ResponseAudit133.md)|The sharp norm is for the scalar projection, with an actual kernel in the vector problem. The physical trial and the exact trajectory use the **same prescribed position**. An order-$k$ shift on one side can leave a nonzero terminal term. An arbitrary early trial does not give uniform control of all tails.|
|329|[Symbol and nonlinear bootstrap](UniformAudit133.md)|Multiply the lower rows at one common boundary parameter, including the identity contribution in the last occupied row. The diagonal inverse may be singular inside. Apply the maximum principle only to the analytic solution. The nonlinear absorption needs both the largest-input split and the small starting radius.|
|330|[Uniform comparison](UniformAudit133.md)|Use consecutive finite terminals on common shrinking disks, a uniform clock estimate and polynomial transport. A fixed-order comparison identifies each limiting jet. Fixed-order constants alone would not imply uniformity in the moving order. No numerical starting order follows from this argument.|
|331–332|[Sampling and stationary solve](GridAudit133.md)|The transform is on the finite analytic family with the held polynomial properly accounted for. Conditioning transfers high-order errors. The sample count presupposes an absolute accuracy on every reading.|
|333|[Upper trajectory and product](GridAudit133.md)|Section 858 only proves $1+28/j$. The printed $1+5/j$ uses Sections 626 and 678 with the common linear rate perturbation. The new calculation retains a second, weaker comparison using 28.|
|334|[Analytic disks](GridAudit133.md)|Delays, different terminal degrees and the held derivative at twice the radius must be kept distinct. No large-disk transfer outside the admissible derivative box is needed.|
|335|[Sign reading and integer replay](GridAudit133.md)|The reference to Section 880 must be replaced by the physical and execution hypotheses in Section 887. A separate Gaussian-integer calculation gave enclosures inside all 80 old rounded intervals. The old failure to decide $X_{309}$ was a limitation of those observations.|

No counterexample was found to these conclusions under the corrected hypotheses. This statement leaves the physical branch and identification assumptions in force. It is separate from the declaration-by-declaration Lean inventory.

## New calculations and limits

1. [Tangent normalization](../paper/Weight133.tex) and [local row](../paper/Window133.tex) use the critical derivative to define weights whose mass away from the initial site is below $2\cdot10^{-45}$. This can be useful only if the initial scalar tail is also controlled. Changing weights alone cannot control the physical forcing.
2. [Two terminal degrees](../paper/Finite133.tex), [all signed remainders](../paper/Signed133.tex), [independent derivation](FiniteAudit133.md), [residual test](ResidualAudit133.md) and [disk audit](UpgradeAudit133.md) keep three distinct calculations separate. The mixed trial leaves the lower jets exact and replaces only one slot. The full degree-6751 terminal is a finite stationary problem with no true lower jets as inputs. The observed trajectories use the shorter degree-2001 terminal. The finite error test on the long problem should be read before planning a high-precision solve.
3. The smaller wall at $M$ is compatible with the common larger wall down to $J$. The proof constructs the short wall directly at degree 2001, with exponent 1000. A previous $j^{-320}$ error multiplied by $j^{k+33}$ need not vanish even at 308. One must not recycle it at the new orders. Both solutions in the common descent fit in the derivative boxes even though their terminal walls are different. The late trial error must be extracted **after** the frame conversion. Recovering a scalar tail from a projected remainder needs Abel summation with reciprocal weights.
4. [Weighted analytic continuation](../paper/extension133.tex), [conformal improvement](../paper/conformal133.tex) and [sharp common contour](../paper/optimal133.tex) reduce the asymptotic remote scale. The positive exponent at $4k$ is small. The stronger $4.5k$ estimate uses a fixed interior level curve. The sharp radius statement restricts both the class of weights and the resonances allowed in the domain. It is not a lower bound on the growth of the true physical coefficients.
5. [Old-grid obstruction](../paper/Price133.tex) fixes an interpolated prefix, and the adverse pair is built in the recorded analytic disk class. Neither perturbation is asserted to solve the physical equations. [New aliases](../paper/Alias133.tex) use an upper bound on the projected inverse and a common-angle chart estimate before taking mesh coefficients.
6. [Optimized local cost](../paper/Reset133.tex) no longer charges a drop between two values already above the reserve. [Exact uncertainty calculation](../paper/Boxes133.tex) handles the same coefficient in both adjacent costs. The maximizer ranges over a product of independent intervals. Correlations in the actual stationary solutions can only reduce the true maximum. In particular a box that fails does not disprove the physical assertion.

## Where a proof could fail next

The quantities still required are the actual finite fold responses across the unmeasured orders and an effective argument for subsequent blocks. Replacing the unknown trial correction by zero would silently replace the stationary solution by a prediction. Even an arbitrarily accurate estimate of the remote contribution cannot justify that step. The analytic tolerances in Section 899 are sufficient residual norms, not a working-precision theorem or a completed high-order solve.
