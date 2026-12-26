# Reproducing the filter computations

This directory accompanies *Sharp relative bounds for recursive low-pass filtering on periodic grids*. The numbers in program names identify related implementations. They are independent of the theorem and section numbers.

## Full version 2.0.0 replay

Use Python 3.12 with assertions enabled and the reference environment including python-flint 0.9.0, mpmath, NumPy and SciPy. Run these commands in this directory.

    python -B check_all.py
    python -B check_all.py identity105 wiener105 shape105 sharp106

The first command checks all 116 named transcripts in [Suite106.log](Suite106.log). The second restricts the replay to four coefficient checks. Allow several minutes for a full replay. It runs up to four jobs. Log comparisons test repeatability and are sensitive to numerical library versions.

For a longer diagnostic run use `python -B StressFold.py` and compare with [StressFold.log](StressFold.log). Signs at order 60 depend on the terminal length. This program discards interval radii. Neither it nor fold105.py certifies a coefficient tail. The proofs describe separately what is certified.

## Earlier standard-library replay

Run these commands in the directory containing this README. The main replay uses only the Python standard library. CPython 3.12.14 was used for the reference run. Keep Python assertions enabled.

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
