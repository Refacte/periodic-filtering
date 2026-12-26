# Lean companion

This directory contains selected formal results for Henry Shin's *Sharp relative bounds for recursive low-pass filtering on periodic grids*. [Checks.log](Checks.log) records 1,100 public declaration checks in 137 modules. The numbers in the filenames distinguish successive groups of implementations.

## Build and check

Use Lean 4.30.0-rc2 through Elan with mathlib at revision `5450b53e5ddc75d46418fabb605edbf36bd0beb6`. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) specify these versions. From this directory, with internet access to install the public dependencies, use

```sh
lake update
lake exe cache get
lake env python -B check.py
```

The recorded run used these pinned versions and already compiled dependencies on LEAN_PATH. Local modules were compiled to fresh temporary directories in dependency order, in parallel groups. For an existing dependency cache with LEAN_PATH set, the sequential command is `python -B check.py --cached`. The checker treats warnings as errors and inspects the reported dependencies on axioms, allowing propext, Classical.choice and Quot.sound. The transcript includes a digest for each source. Platform and ordering differences can affect the appearance of the log.

## Scope

The repository includes proofs of geometric estimates, polynomial and moment identities, bounds on errors, sign tests and conditional comparison lemmas. The newest modules are [Ray106](Ray106.lean), [Window106](Window106.lean), [Projection106](Projection106.lean) and [Nested106](Nested106.lean). These check selected parts of the determinant transport, extraction, projection and discrete norm proofs. Earlier examples include

* [Support90](Support90.lean) for local root enclosures, the longer linear test and the budget comparison.
* [Secant90](Secant90.lean) for positive secants and forced difference equations.
* [Sharp90](Sharp90.lean) and [Price90](Price90.lean) for quadratic minimization, projection and rate comparisons.
* [Joint91](Joint91.lean) for uniform control of the ratios of positive gaps under explicit coefficient assumptions.
* [Tie91](Tie91.lean) for cubic terms, the reflection and change of variable, loss bounds and the sign decision at a leading tie.

These checks establish the declarations with their stated hypotheses. They do not formalize the entire manuscript, the Python programs or all analytic limit arguments.
