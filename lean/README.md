# Lean companion

This directory contains selected formal results for Henry Shin's *Sharp relative bounds for recursive low-pass filtering on periodic grids*. The [statement map](StatementMap.csv) pairs each of the 387 numbered theorems with an example declaration and lists the remaining work needed to apply it. Its paths start at the repository root. Use the label to locate the theorem in the [paper sources](../paper/main.tex).

## Reading the evidence

The map measures this directory alone. The [separate addendum](../lean-addendum/README.md) completes Theorem 377 in the paper's finite real model, including the existence and uniqueness of the contact polygon, an attaining path and the bound for every admissible path. It also verifies equality of minima for Theorem 375, the attainment part of Theorem 378 and a conditional forecast estimate for §1001. The linear operation counts remain outside this proof. See the addendum for the exact hypotheses and replay instructions.

The map classifies 32 statements as complete abstract matches, 254 as having a verified component and 101 as having a related check. These judgments concern mathematical scope and require reading the hypotheses. The map does not measure how much work remains.

The 296 Lean source files contain 2,139 theorem or lemma reports and 15 definition reports. [Checks.log](Checks.log) records 1,672 checks for the 248 regular modules. The 17 supplementary groups add 482 distinct results. The counts include [Innovation129](Innovation129.lean) and [Intervals131](endpoints131/Intervals131.lean) once each even though they also occur as dependencies in later transcripts.

* For the signed response, [Limit132](projection132/Limit132.lean) proves an abstract weighted representation, the bound and the sharp constant via impulses. Its site identity keeps the terminal limit. For Theorem 327, identifying the physical adjoint with this model remains a paper argument. [Abel132](projection132/Abel132.lean) gives an adverse budget test under mass, cost and convergence assumptions.
* [Fold132](projection132/Fold132.lean) proves identities for derivative cancellation and the truncated multiplier under the vanishing product hypotheses. [Scalar132](projection132/Scalar132.lean) handles scalar inequalities and algebraic cancellation. The analytic bootstrap remains outside Lean.
* For Theorem 335, [Measured132](arithmetic132/Measured132.lean) checks weighted charges for 215 rows, the dyadic displacement test and a rational amplification inequality. [Readings132](endpoints132/Readings132.lean) uses 80 signed endpoints and 56 centered differences. Given the corresponding real enclosures, the implications include a negative sign at 229, positive signs from 230 through 308 and a normalized gap above 0.47027 for indices 252 through 307. If a least index of permanent positivity exists, it is 230 or at least 310. This describes the first computation only. The corrected reference for the assumptions of Theorem 335 is §887.
* The later calculation extends the conditional signs through 370. The [two-sided recurrence comparison](formal136/Sandwich136.lean) holds for abstract initial and increment bounds. Establishing these inputs over the intervening physical range is an open step. The first unresolved sign is 371.
* The measurement and endpoint scripts compare generated inputs with literal Lean data. Trajectory integration, ball arithmetic, the Fourier transform, analytic continuation and the identification of the physical sequence still require separate justification. See the [computation guide](../computations/README.md).

Earlier modules include [Ray106](Ray106.lean), [Window106](Window106.lean), [Projection106](Projection106.lean) and [Nested106](Nested106.lean) for selected parts of the determinant transport, extraction, projection and discrete norm proofs.

* [Support90](Support90.lean) for local root enclosures, the longer linear test and the budget comparison.
* [Secant90](Secant90.lean) for positive secants and forced difference equations.
* [Sharp90](Sharp90.lean) and [Price90](Price90.lean) for quadratic minimization, projection and rate comparisons.
* [Joint91](Joint91.lean) for uniform control of the ratios of positive gaps under explicit coefficient assumptions.
* [Tie91](Tie91.lean) for cubic terms, the reflection and change of variable, loss bounds and the sign decision at a leading tie.

## Reproduce the checks

Use Python 3.12 with assertions enabled. From this directory, run `python -B inventory.py` to compare source digests with the transcripts and verify the statement map's locations. Preserve the original line endings. This quick audit only reads files.

For a rebuild, use Elan with Lean 4.30.0-rc2 and mathlib at revision `5450b53e5ddc75d46418fabb605edbf36bd0beb6`. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) specify these versions. Install the Python dependencies in the [computation guide](../computations/README.md) for the table generators. From this directory, set up the public dependencies and check the regular modules.

```sh
lake update
lake exe cache get
lake env python -B check.py
lake env python -B kernel129.py
```

The first Python command recompiles the regular sources in a temporary directory and checks the reported axioms. [parallel85.py](parallel85.py) runs the same checks in groups with up to six workers. The second Python command recompiles, compares the reports and replays the explicit targets using the installed Lean checker. See [Replay129.log](Replay129.log). The scripts require the checker source supplied by the pinned toolchain. Replay trusts the imports of each target.

Each of the following commands checks a supplementary group, including a replay of its named modules. Their individual transcripts are in the corresponding subdirectories.

```sh
lake env python -B verifyMeasured128.py
lake env python -B verifyMeasured129.py
lake env python -B verifyObservations129.py
lake env python -B verifyFormal130.py
lake env python -B verifyMeasured131.py
lake env python -B verifyIntervals131.py
lake env python -B verifyProjection132.py
lake env python -B verifyMeasured132.py
lake env python -B verifyIntervals132.py
lake env python -B verifyMeasured133.py
lake env python -B verifyIntervals133.py
lake env python -B verifyFormal133.py
lake env python -B verifyFormal134.py
lake env python -B verifyDots134.py
lake env python -B verifyFormal135.py
lake env python -B verifyBank135.py
lake env python -B verifyFormal136.py
```

The recorded checks used matching compiled dependencies on `LEAN_PATH`. In such an environment omit `lake env` and use `python -B check.py --cached` or `python -B parallel85.py --cached` for the regular build. Warnings are treated as errors. Reported transitive axiom dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. Platform and scheduling differences can affect transcript order and version strings.
