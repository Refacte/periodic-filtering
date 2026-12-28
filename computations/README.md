# Reproducing the filter computations

Program suffixes identify related implementations. They are independent of theorem and section numbers. Run the commands below in this directory with assertions enabled. Keep the sibling [Lean directory](../lean/README.md) in place. Some programs reconstruct exact data and compare them with the Lean sources. The Lean build is a separate step.

## Version 3.0.0 replay

The reference environment uses CPython 3.12.14, python-flint 0.9.0 with FLINT 3.6.0, mpmath 1.4.1, NumPy 2.3.5 and SciPy 1.18.1. Preserve file bytes on extraction or checkout. Some checks compare SHA-256 digests, including line endings. Keep the distributed files intact and use a separate copy for experiments.

```sh
python -B check_all.py
python -B check_all.py review132 spacing132 slope132 tangent132 velocity132 uniform132 sector132 alias132 evidence132 read132 witness132 sample132 strip132
python -B check_all.py identity105 wiener105 shape105 sharp106
```

The first command runs all 293 transcript comparisons in [Suite132.log](Suite132.log), with up to four jobs at a time. Allow several minutes. The first 116 entries reproduce [Suite106.log](Suite106.log) from version 2.0.0. The remaining 177 cover subsequent calculations. Sixteen historical Lean file inventories are outside this numerical suite. The second command selects the 13 checks in the final group, and the third selects four earlier coefficient checks. The runner accepts any subset of the names in the second column. A successful replay checks the process exit status, printed results and line counts against the recorded outputs. Library versions can affect the printed values.

## Reading the final sign calculation

1. [evidence132.py](evidence132.py) checks input digests and all 215 representatives of the 429-point circle against the [ledger](circle132/runs.jsonl). It parses the dyadic positions and residual bounds, compares the positions to the preceding run and tests rejection of five damaged records per representative. The earlier grids are retained for comparison.
2. [read132.py](read132.py) uses these measurements, the compressed coefficient data in `jets118.gz` and the stated error bounds. Under the analytic hypotheses in the paper, [the transcript](read132.log) gives a negative sign at 229 and positive signs at orders 230 through 308. The centered differences exceed 0.47027 for indices 252 through 307. The interval at order 309 includes zero. Permanent onset at 230 remains open.
3. [witness132.py](witness132.py) and [sample132.py](sample132.py) compare generated arithmetic data and interval endpoints with the companion Lean files. Run without `--write` to check the supplied files. The Lean statements describe the consequences of the inputs. They leave the numerical measurements and the analytic passage to the physical series as separate proof obligations.

The full transcript suite reads the recorded sweeps. To regenerate the final grid independently, run the following in a scratch copy with a fresh output directory outside the computations directory. Use just one coordinator for that directory. The last argument to the first command sets the number of workers.

```sh
python -B paths132.py ../repetition132 4
python -B evidence132.py ../repetition132
python -B read132.py ../repetition132
```

This optional run is expensive. Each of the 215 representatives uses 20,999 ordinary sites and a fold with a final residual sweep at 1,420 decimal digits. Trial names, timestamps and the ledger change on regeneration. Check the residuals, enclosures and sign claims on the fresh results. The `--partial` mode in the readers is for diagnostics and cannot certify a completed run.

## Earlier diagnostics

For a longer diagnostic run use `python -B StressFold.py` and compare with [StressFold.log](StressFold.log). Signs at order 60 depend on the terminal length. This program discards interval radii. Neither it nor fold105.py certifies a coefficient tail. The proofs describe separately what is certified.

## Earlier standard-library replay

Run these commands in the directory containing this README. This earlier replay uses only the Python standard library. CPython 3.12.14 was used for the reference run. Keep Python assertions enabled.

```sh
python -B -S price90.py
python -B -S rank90.py
python -B -S support90.py
python -B -S tie91.py
python -B -S reproduce.py
```

The first four commands run individual checks. The fifth runs all 27 standard-library checks, including those four. Use `python -B -S reproduce.py -j 2` for two concurrent jobs. Some checkers also use worker processes internally. The full replay includes computationally expensive exact rational calculations.

The seven optional examples call numerical solvers. In an environment with NumPy, SciPy and mpmath installed, run

```sh
python -B reproduce.py --group examples
```

The reference run used NumPy 2.3.5, SciPy 1.18.1 and mpmath 1.4.1. The combined command is `python -B reproduce.py --group all`. Use the default standard-library group if numerical dependencies are unavailable.

Each program runs in a fresh process. The runner compares standard output with the included UTF-8 transcripts, ignoring line-ending differences. A failing process, a missing or empty transcript, or a text mismatch gives a nonzero exit code. An exact transcript match is a reproducibility check. The mathematical certificates depend on the inequalities in the programs and the arguments in the paper. Machine-dependent proposal choices can change subdivision counts and numerical output even when all inequalities pass. For a mismatch, run the individual script and check its output and exit status.

## Map to the manuscript

| Sections | Programs | Purpose |
| --- | --- | --- |
| 1–13 | `witness81.py`, `replay81.py`, `coupled81.py` | Verify two stored rational filters. The optional examples also synthesize filters on the given patterns. |
| 14–30 | `sharp82.py`, `replay82.py`, `scale82.py` | Check the slow-pole limit and run optional overlap and panel-resolution examples. |
| 31–57 | `fold83.py`, `verify84.py`, `lift84.py` | Illustrate the stationarity equations and check assembled rational filters, including the very slow rate. |
| 58–64 | `join84.py`, `caps84.py` | Cross-check short one-pole designs by panel and switch-area estimates. |
| 65–84 | `verify85.py`, `moderate85.py`, `noisecheck85.py` | Verify compressed banks, polygon transfer, and noise gaps. The transcripts `original85.log` and `cross85.log` use `verify85.py original` and `verify85.py cross`. |
| 85–105 | `amplitude86.py`, `classify86.py`, `islands86.py`, `repeat86.py` | Enclose the amplitude, check 34 sign data sets and replay two independent calculations on the sign tables. |
| 106–127 | `intervals87.py` | Check the rate and gain windows of Section 119. |
| 128–149 | `low88.py`, `band88.py`, `profile88.py` | Verify the finite-budget inequalities, the middle-rate bound and the amplitude strips. |
| 150–173 | `zero89.py`, `mid89.py`, `upper89.py`, `orbitcoeff89.py`, `trajectory88.py` | Check short budgets and critical coefficients. The optional trajectory calculation is a finite numerical diagnostic. |
| 174–193 | `price90.py` | Bound the critical risk and leading prices using strict sign intervals and a supporting plane. The convergence proofs are analytic. |
| 194–199 | `rank90.py`, `price90.py` | Check 100 synthetic quadratic problems exactly and certify the two endpoint signs for the rate threshold. |
| 200–201 | `support90.py` | Check the stronger separation using a longer linear test and refined short-budget targets. |
| 202–210 | `tie91.py`, `tiecheck91.py` | Enclose the two cubic differences and threshold shifts. The second program is an optional high-precision numerical diagnostic. |

## Data and scope

* `witness81.json` and `slow81.json` contain the frozen rules for Section 13. The replay uses `witness81.log`.
* `cases84/`, `cases85/` and `signs86/` contain the rational proposals and data checked by their corresponding programs. `zero89.json` contains integer witnesses for the short-prefix tests.
* Additional Python modules supply the math routines used by the checks and the examples. `examples84.py`, `make85.py` and `propose86.py` generate optional proposals. Run generators in a separate copy since they can overwrite supplied data. The standard-library replay reads the stored proposals.
* The interval calculations use integer or rational bounds. Some programs also use floating-point proposals or examples, as described in the manuscript. An incorrect proposal can cause a checker to stop. No numerical solver status is a proof of the manuscript's asymptotic claims. The companion Lean development has its own instructions and scope.
