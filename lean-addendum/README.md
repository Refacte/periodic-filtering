# Signed filters under interval constraints

This Lean addendum proves the finite optimization theorem in §§984–985 (Theorem 377), including existence and uniqueness of the contact polygon, the minimum value, and a feasible signed path attaining it. It also proves the equality of the two optimization problems in §981, attainment over all endpoints, and a conditional sign test for coherent forecasts in §1001. The [coverage map](Coverage.md) specifies the assumptions and remaining gaps.

Start with [two_walls](Endpoint.lean) for the optimization result and [conditional_sign](Coherent.lean) for the forecast result. These are statements over the real numbers. The code gives mathematical existence and bounds. It does not implement the proposed linear-time scan or verify any physical input measurements.

## Verification

The package uses Lean `v4.30.0-rc2`, Mathlib commit `5450b53e5ddc75d46418fabb605edbf36bd0beb6`, Python 3.10 or later and the Python standard library. Use an Elan installation with the Lean distribution sources, including LeanChecker.lean. Run these commands in this directory to install the pinned dependencies and verify the package.

```sh
lake update
lake exe cache get
lake env python -B verify.py
```

With the pinned toolchain and a matching built Mathlib checkout already available, one can instead run `python -B verify.py` with `LEAN_PATH` set to the library paths of Mathlib and its dependencies. This is the configuration used for the [check log](Checks.log).

The verifier compiles all five sources in an empty temporary directory, with warnings treated as errors. It checks every theorem and lemma against a matching `#print axioms` report. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. It then uses the pinned Lean distribution's `replayFromImports` to replay each local module against its imports. Lean and the imported Mathlib environment remain trusted. The temporary driver uses the Lean checker API and contributes no declarations to the mathematics.

The final comparison covers the full report, including SHA-256 digests of the Lean sources with LF line endings. A successful check ends with the replay and statement counts. The 42 reported statements include nine from the supplied prerequisite [Taut136.lean](Taut136.lean) and 33 from the four new modules. These counts refer to declarations, not numbered results in the paper.
