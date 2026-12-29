# Reproducing the filter computations

## Version 4.0.0

The manuscript reports a negative signed coefficient at 229 and positive ones from 230 through 370, conditional on the analytic and arithmetic hypotheses of Sections 887 and 939. The first open sign is at 371. The new comparison for the distant tail leaves a finite interval unresolved.

Run these commands from the `computations` directory with assertions enabled. Use the pinned software versions below and keep the [Lean sources](../lean/README.md) adjacent to this directory. For a fast check start with the first command.

```sh
python -B check_all.py docket134 read135 audit357 project136
python -B check_all.py taut136 raw136 noise136 independent368 both136 powers136 cubic136 count136 repair136 project136
python -B check_all.py
```

The last command compares transcripts for 350 programs in [Suite136.log](Suite136.log) using up to four workers. The initial 293 comparisons are retained from [Suite132.log](Suite132.log). The 57 additional ones concern Theorems 336–387 and the review of the preceding results. Twenty historical Lean inventory reports fall outside this numerical count. Fresh Lean compilation and kernel replay are separate steps. Running the whole suite can be expensive. The checks consume the stored measurements and do not start a trajectory sweep.

The reference environment uses CPython 3.12.14, python-flint 0.9.0 with FLINT 3.6.0, mpmath 1.4.1, NumPy 2.3.5 and SciPy 1.18.1. Preserve the exact file bytes and line endings. Names ending in numbers identify related programs and numerical inputs. Older source comments referring to the package root in a command mean this directory.

### Evidence for the signs

| Data | Terminal degree | Circle size | Representatives | Scope |
|---|---:|---:|---:|---|
| [circle133](circle133/runs.jsonl) | 2001 | 429 | 215 of 215 | Through order 323, checked by [read133](read133.log) and [nextgrid133](nextgrid133.log) |
| [circle134](circle134/runs.jsonl) | 2351 | 489 | 245 of 245 | Through order 370, checked by [read135](read135.log) and [audit357](audit357.log) |
| [block134](block134/runs.jsonl) | 4001 | 744 | 7 of 373 | Partial data for the order-543 problem, including the three [fast134](fast134/runs.jsonl) trials |
| [pilot134](pilot134/runs.jsonl) | 4401 | 744 | 3 of 373 | Pilot comparisons only |
| [deep134](deep134/runs.jsonl) | 6751 | 2048 | 2 completed of 3 attempted | Two real controls only. The interrupted index 512 has no position and is excluded. |

* [evidence133.py](evidence133.py) and [docket134.py](docket134.py) validate ledger entries, residual prices, exact dyadics, grid identities and rejections of damaged inputs. The recorded data contain the final position and component bounds. Regenerating all internal states requires running the solver. The two completed grids are independent. Neither the terminal degrees nor the partial trajectories are mixed in a Fourier estimate.
* Use [read135.py](read135.py) for the corrected next-order diagnostic on the 489-node grid. The earlier [read134.py](read134.py) remains available to reproduce its historical output. [audit357.py](audit357.py) checks the single change in the next-order normalization and verifies all 100 preceding intervals and 98 gaps. The corrected normalized center of approximately 6.742 is smaller than the measurement allowance of approximately 27.995. [project136.py](project136.py) checks the projection directly, including rejection of incompatible data.
* [integer134.py](integer134.py), [input134.py](input134.py), [bridge134.py](bridge134.py) and [bands134.py](bands134.py) compare generated Lean inputs against the distributed files. Run without `--write` for comparisons. The exact finite arithmetic leaves the physical branch, analytic estimates and measurement assumptions to the paper.
* [pilots134.py](pilots134.py) checks the partial data, including a zero-step restart in a temporary directory. The checks explicitly reject incomplete readout and data corruption. The [input record](block134/inputs.json) pins the worker sources and numerical seed.

### New estimates and their limits

| Sections | Numerical support | Limit of the check |
|---|---|---|
| 984–987 | [taut136.py](taut136.py) tests interval constraints, extremizers and the two hulls | The worst-case budgets are prescribed |
| 988–991 | [raw136.py](raw136.py) encloses the auxiliary complex circle and the reduced chain constants | Branch selection and limiting identification use the analytic argument |
| 992–994 | [noise136.py](noise136.py) and [independent368.py](independent368.py) check the polynomial loads and interpolation | These compare admissible perturbations and do not determine the next physical sign |
| 995–1002 | [powers136.py](powers136.py) and [both136.py](both136.py) check the scale inequalities and both error directions | The contour argument and induction supply the infinite-range assertions |
| 1003–1008 | [cubic136.py](cubic136.py) and [count136.py](count136.py) check the alias and sampling constants | The lower bound concerns the stated analytic information model |
| 1009–1010 | [repair136.py](repair136.py) identifies a candidate refinement order and prices alternative grids | The required revised centers and residuals remain unmeasured |

### Optional independent regeneration

Use an isolated working copy with a fresh external output directory and only one coordinator for each run. Regenerating trajectories may use many hours. These examples use four workers.

```sh
python -B paths133.py ../repetition133 4
python -B evidence133.py ../repetition133
python -B read133.py ../repetition133
python -B launch134.py ../repetition134 4
python -B -c "from read135 import P, load, estimate; estimate(489, 2351, load(489, 2351, P('../repetition134')))"
```

For the 744-node, degree-4001 problem, copy the seven-representative data to a fresh location first. The second command below checks the copied run without adding trajectories. Only a complete validated run of 373 representatives permits the final transform.

```sh
python -B -c "import shutil; shutil.copytree('block134','../repetition543')"
python -B package543.py ../repetition543 2 0
```

To extend a verified copy by at most four representatives, use `python -B package543.py ../repetition543 2 4`. Omitting the last argument runs the remaining representatives. Before resuming an interrupted run, reconcile the lock, files, ledger and live workers. Run `python -B read135.py ../repetition543 4001` only after completion. This release contains no complete 744-node result.

## Version 3.0.0 subset

The reference environment uses CPython 3.12.14, python-flint 0.9.0 with FLINT 3.6.0, mpmath 1.4.1, NumPy 2.3.5 and SciPy 1.18.1. Preserve file bytes on extraction or checkout. Some checks compare SHA-256 digests, including line endings. Keep the distributed files intact and use a separate copy for experiments.

```sh
python -B -c "import pathlib, subprocess, sys; subprocess.run([sys.executable, '-B', 'check_all.py', *[s.split()[1] for s in pathlib.Path('Suite132.log').read_text().splitlines()]], check=True)"
python -B check_all.py review132 spacing132 slope132 tangent132 velocity132 uniform132 sector132 alias132 evidence132 read132 witness132 sample132 strip132
python -B check_all.py identity105 wiener105 shape105 sharp106
```

The first command runs all 293 transcript comparisons in [Suite132.log](Suite132.log), with up to four jobs at a time. Allow several minutes. The first 116 entries reproduce [Suite106.log](Suite106.log) from version 2.0.0. The remaining 177 cover subsequent calculations. Sixteen historical Lean file inventories are outside this numerical suite. The second command selects the 13 checks in the final group, and the third selects four earlier coefficient checks. The runner accepts any subset of the names in the second column. A successful replay checks the process exit status, printed results and line counts against the recorded outputs. Library versions can affect the printed values.

## Reading the version 3.0.0 sign calculation

1. [evidence132.py](evidence132.py) checks input digests and all 215 representatives of the 429-point circle against the [ledger](circle132/runs.jsonl). It parses the dyadic positions and residual bounds, compares the positions to the preceding run and tests rejection of five damaged records per representative. The earlier grids are retained for comparison.
2. [read132.py](read132.py) uses these measurements, the compressed coefficient data in `jets118.gz` and the stated error bounds. Under the analytic hypotheses in the paper, [the transcript](read132.log) gives a negative sign at 229 and positive signs at orders 230 through 308. The centered differences exceed 0.47027 for indices 252 through 307. The interval at order 309 includes zero. Permanent onset at 230 remains open.
3. [witness132.py](witness132.py) and [sample132.py](sample132.py) compare generated arithmetic data and interval endpoints with the companion Lean files. Run without `--write` to check the supplied files. The Lean statements describe the consequences of the inputs. They leave the numerical measurements and the analytic passage to the physical series as separate proof obligations.

The full transcript suite reads the recorded sweeps. To regenerate the version 3.0.0 grid independently, run the following in a scratch copy with a fresh output directory outside the computations directory. Use just one coordinator for that directory. The last argument to the first command sets the number of workers.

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
