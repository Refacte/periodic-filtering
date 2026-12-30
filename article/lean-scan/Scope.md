# Signed recurrence scan under interval budgets

**Henry Shin · Formal supplement · 29 December 2026**

[Four-page proof](DualScan.pdf) · [TeX](DualScan.tex) · [Full Lean report](ScanChecks.log) · [Rational example](dual_scan.py) · [Benchmark transcript](DualScan.log)

Start here for the extended package. [README.md](README.md), [Coverage.md](Coverage.md), the five original Lean files, their verification driver and the pinned dependency configuration preserve the earlier release. The older limits on the online scan describe those files alone. The full verification now includes nine further modules. It proves the endpoint claims of Theorems 375, 377 and 378 in the stated real-deque model. This is an alternative algorithm for the same all-ends problem as §§985–987 of [the preprint](https://github.com/Refacte/periodic-filtering/releases/tag/v4.0.0). The original two-hull implementation remains a separate proof obligation.

## Reproduction

With Elan, the Lean 4.30.0-rc2 distribution including its LeanChecker source, Python 3.10 or later and the pinned Lake configuration, run from this directory with assertions enabled.

~~~sh
lake update
lake exe cache get
lake env python -B verify_scan.py
python -B dual_scan.py
~~~

With the pinned Lean toolchain and the compiled libraries of Mathlib revision 5450b53e5ddc75d46418fabb605edbf36bd0beb6 and its dependencies already on LEAN_PATH, omit the lake env prefix in the third command. That is the tested configuration. The driver calls Elan explicitly. Lake's earlier target list by itself covers only the earlier modules. The expanded verifier checks every listed module in a clean temporary directory.

The [driver](verify_scan.py) compiles all 14 sources in dependency order, treats warnings as errors, checks the 93 theorem and lemma reports against the allowed axioms and replays the local declarations against their imports. It checks the original 42 statements first. There are 51 additional checked statements. Only propext, Classical.choice and Quot.sound are permitted. Imports, including the compiled Mathlib environment, Lean and the execution environment remain trusted. The driver compares the full report to ScanChecks.log, including the source digests with LF line endings. To rebuild the paper use pdfLaTeX twice on DualScan.tex.

## Statement map

| Code | Result |
|---|---|
| [Endpoint](Endpoint.lean), [Suffix](Suffix.lean) | Earlier Theorem 377, including attainment and uniqueness. Theorem 375 equality of suffix and all-interval optima under decreasing normalized increments. |
| [Strip](Strip.lean), [Deque](Deque.lean) | Existence and determinism of the two endpoint cuts. Balance of insertions, deletions and live cells. |
| [Pin](Pin.lean), [Scan](Scan.lean) | Extending a terminal witness at a prescribed slope. A reachable deque returns the exact reward of a contact polygon. |
| [Ends](Ends.lean) | A single forward trace, agreement of shared prefixes, and sharp endpoint and global minima over paths admissible for the full horizon. |
| [Machine](Machine.lean), [Realtime](Realtime.lean) | Explicit functional recursion for a double-ended queue satisfying the stated operations. The finite guards suffice. The functions use a single input row at a time, without lookahead. See feed_minima and feed_global. |
| [Charges](Charges.lean) | Branch accounting, linear work for arbitrary constant tariffs and the numerical table in the proof note. |
| [Joint](Joint.lean) | Theorem 375 for the same real recurrence. The result includes $b_i=a^2(1-r_i)/(1+r_i)$ via affine_falls and feed_affine. The general hull formula of Theorem 370 and the moving-index implementation are separate. |

In the code edge i goes from i to i+1. The real input satisfies $0<r_i<1$, $b_i\ge 0$ and $B\ge0$. Predictions and the initial value are arbitrary fixed reals. The suffix specialization assumes $b_i/t_i$ nonincreasing with $t_i$ as in the note. The all-interval result permits arbitrary nonnegative increments. Admissible paths attaining different endpoints may differ. The verified claim gives the value of each minimum without a traceback.

## Operation model and limits

A cell stores five reals. At prefix m the number of live cells plus the cumulative number of discarded cells is $2m$. A sweep inspects one retained cell in addition to every discarded cell. The sum of the two sweep test counts is at most $4m$ through that prefix. A single update can visit a linear number of cells. With a constant-time deque, a constant number of registers and an iterative loop the algorithm uses linear storage. The list model witnesses consistency of the abstract operations. Its right-end operation does not have a constant-time guarantee.

The Lean cost semantics charges the tests and actions of the same branches as the functional program. The numerical prices count arithmetic on reals. A real division, multiplication or addition/subtraction costs one field operation. A square costs one multiplication. The primitive price assignments are checked by inspection in the note. Lean proves the resulting total bounds. Natural-number control counters, memory layout, compiler behavior, hardware runtime, finite precision, the Python implementation and bit complexity are outside this model. Forming affine increments from scratch adds constant work per row.

## Numerical check

The [independent Python implementation](dual_scan.py) stores rational breakpoints. To evaluate a reward term with $d\ge0$ and span $t>0$, it computes the exact integer floor of $2^p\sqrt{t^2d}$ by an integer square root of a rational floor. The next integer gives an upper bound, or the same integer if the square is exact. Scores never enter clipping decisions. Each new reward adds at most one such outward step to a previously stored interval. Hence the score width at row m is at most $m2^{-p}$ and the signed output width is at most $p_m m2^{-p}$, where $p_m$ is the product of the multipliers. This last roundoff argument is on paper.

The short oracle enumerates possible contacts and wall choices, stopping at the first valid polygon. Uniqueness from Theorem 377 suffices. It evaluates that polygon at 64 extra bits and checks interval overlap. There are 168 inputs and 816 endpoints. Four further cases of length 4,096 test ties, sparse jumps, equal normalized rates and rapidly growing rates. They check counts and interval widths. The tests supply no new physical observations and do not imply permanent positivity.

## Relation to earlier algorithms

The clipping recursion, after centering, is the forward total-variation message for a quadratic chain. See [Johnson (2013)](https://doi.org/10.1080/10618600.2012.681238) and [Kolmogorov, Pock and Rolinek, Figure 3 and §4.1](https://arxiv.org/abs/1502.07770). The supplement transports the square-root reward along these messages and proves the signed, interval-constrained result. We make no priority claim for clipping, the deque organization or the basic linear-time method.

OpenAI Codex assisted with mathematical development, formalization, numerical tests, literature checking and drafting.
