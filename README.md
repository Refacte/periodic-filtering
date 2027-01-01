# How many states does a sampled filter need?

**Henry Shin · Sharp minimax rates on periodic grids · Preprint v6.1.0 · 1 January 2027**

[Paper](sampled-filter/Article.pdf) · [Reproduction guide](sampled-filter/README.md) · [Proof of the state bounds](sampled-filter/paper/states.tex) · [Release](https://github.com/Refacte/periodic-filtering/releases/tag/v6.1.0)

Start with the two sampling schedules on page 22. For one fixed two-pole filter, three observations per period and a specified shrinking noise band, two recursive states suffice on the uniform schedule. Matching that order of excess error on the irregular schedule requires a state dimension growing as the two-thirds power of the delay length. Theorem 8 supplies the matching construction and lower bound. The result assumes a buffer of past observations, a stable linear transition once per period, exact arithmetic and full history.

The earlier research editions and supplements remain available below. Their Lean results cover parts of the earlier arguments. The new state bounds are analytic.

---

# Periodic filters, accelerated inversion and sharp zero counts

**Henry Shin · Research edition · 30 December 2026**

[Article](article/Article.pdf) · [Research guide](article/README.md) · [Lean proofs and scope](article/Lean-guide.md) · [Numerical experiments](article/benchmark/README.md)

The [main article](article/Article.pdf) studies sharp relative minimax rates for recursive filters on periodic and uniform grids. The [binary location problem](article/Notes/Binary.pdf) leads to a quadratic escape rate in the [small-bias analysis](article/Notes/Rare.pdf).

For arbitrary-accuracy inversion, begin with [Theorems 51–56](article/Notes/General.pdf), followed by [Theorems 57–61](article/Notes/Swift.pdf). The latter gives an exact integer recurrence and certified secant algorithm. Sections 4 and 5 prove sharp zero counts for the periodic coefficients and a rule for completing a list of 69 real zeros. Use [brisk.py](article/Notes/brisk.py) for inversion and [sharpzeros.py](article/Notes/sharpzeros.py) for the interval calculation. The research guide gives reproduction instructions. The Lean guide distinguishes formal results from analytic and interval proofs.

Earlier research materials remain below.

---

# Minimax recursive filters and binary location estimates

**Henry Shin · Research preprint and supplements · 30 December 2026**

[Article](article/Article.pdf) · [Complete guide](article/README.md) · [Lean proofs and scope](article/Lean-guide.md) · [Numerical examples](article/benchmark/README.md)

The [main article](article/Article.pdf) studies the relative cost of implementing minimax filters on periodic and uniform grids. For the boundary problem start with [balance costs and acceleration](article/Notes/Acceleration.pdf), Theorems 13–14. The exact correction of a finite chain of moment constraints leads to a weighted piecewise linear norm problem.

[Binary location estimates and sharp finite corrections](article/Notes/Binary.pdf) develops this connection for an unknown bounded integer observed with one binary error. Theorems 20–23 give the minimax rule and unique prior, an expansion to any fixed order at fixed bias, and a strictly positive fifth-order term in the fair case. The coefficient is enclosed by [integer arithmetic](article/Notes/fifth.py). The expansions have written proofs. The Lean supplement covers the finite minimax rule and the row thresholds, along with earlier results detailed in its guide.

[Proof audit](Review151.md) · [Extra checks](Stress.py) · [Literature comparison](Literature.md)

[Supplementary calculations](additional/) preserve earlier variants and exploratory checks by edition. Use the article directory for the current results. The older preprint and all its original directories remain below.

---

# Sharp relative bounds for recursive low-pass filtering on periodic grids

**Henry Shin · Research preprint · Version 4.0.0 · 29 December 2026**

[Read the paper](periodic-filtering.pdf) · [Computational certificates](computations/README.md) · [Lean verification](lean/README.md) · [Lean addendum](lean-addendum/README.md) · [Release files](https://github.com/Refacte/periodic-filtering/releases/tag/v4.0.0)

How much accuracy is lost when a filter has only a finite window of freely chosen taps, followed by a recurrence? The paper studies minimax recovery of a continuous-time low-pass output from noisy samples. Sampling times can be irregular within a period. The target can be a positive mixture of exponential kernels.

The comparison removes the unavoidable noise floor from both risks. A general finite construction has a uniform relative guarantee. For one exponential kernel on the integer grid, the optimal stride can be analyzed more precisely.

## What changed in version 4.0.0

The [1,014-page paper](periodic-filtering.pdf) adds Theorems 336–387 on pages 891–1,014. For the filtering algorithm itself, start with pages 1–31. The [proof guide](proofs/README.md) gives the assumptions, corrections and open questions.

* **Where do the signs stand?** Under the identification and certificate hypotheses of §§839, 887 and 939, the signed coefficient at 229 is negative and those from 230 to 370 are positive. Permanent positivity begins at 230 or at an index at least 372. **The first unresolved sign is 371.** The remote tail bound leaves a finite range unproved.
* **Which data support this?** The shorter 489-node grid has all 245 independent representatives. The order-543 computation has seven of 373. The [ledger guide](computations/README.md) separates the two. The proposed refinement of Theorem 387 is a design without new measurements.
* **Which new results stand on their own?** Theorem 377 characterizes the exact minimum of a signed recurrence subject to every interval budget. Theorem 378 gives a linear scan in the arithmetic model. Theorem 386 gives a sharp sampling count in the independent disk class defined there. Its lower bound has that class as its domain.

The [standalone Lean addendum](lean-addendum/README.md) proves the two-wall characterization and signed attainment, with further results on suffix constraints and conditional forecast bounds. The operation count in Theorem 378 and full physical certificate remain outside the formal proof.

## Earlier results in version 3.0.0

The [890-page third release](https://github.com/Refacte/periodic-filtering/releases/tag/v3.0.0) added Theorems 107–335. The first part develops the filter design. The second part studies a small-mesh expansion associated with the one-pole problem. Its regular power series diverges even though its first terms can be useful. The [proof guide](proofs/README.md) links the arguments, subsequent corrections and numerical certificates.

| Question | Result | Pages |
|---|---|---|
| Does the regular series for the physical filter converge? | It has ordinary radius zero and exact Gevrey order one. Its derivative Borel transform has radius $2\pi^2$. | 508–533 |
| Do the coefficients eventually alternate? | The two endpoint contributions give eventual alternation and an effective sufficient bound. See also the [qualification for Theorem 137](proofs/Checks113.md). | 534–558 |
| How much can distant errors affect the signed response? | A sharp norm bound and an exponentially small tail beyond six times the order. The tail estimate is asymptotic and leaves the finite range to be bounded. | 867–886 |
| Does permanent alternation start at 230? | Theorem 335 gives a negative signed coefficient at 229 and positive ones at 230 through 308 under the hypotheses of Section 887 (reference corrected in v4). The original interval at 309 contained zero. At that stage the alternatives were 230 or at least 310. | 887–890 |

The last result uses 215 independent representatives of a 429-point grid. The [computation guide](computations/README.md) distinguishes replay on those records from regenerating the trajectories. The [Lean statement map](lean/StatementMap.csv) identifies the verified parts and remaining hypotheses. For open questions in intermediate sections, consult the later results and corrections in the proof guide.

## A guide to the filter design

| Design question | Result | Pages |
|---|---|---|
| How many samples are needed for near-optimal recovery? | Independent windows give relative loss of order $1/B$. Matching overlapping targets improves the upper bound to order $1/B^2$. | 1–31 |
| Can assembled rules be checked without a long explicit tail? | Compressed price bounds and examples for noisy multiscale banks. | 32–65 |
| Which stride minimizes the worst relative excess? | Stride one wins at every positive last-free-lag budget. For every competitor the worst excess is at least 1.20 times the prescribed stride-one excess, even with an optimized multiplier. | 151–164, 201–202 |
| Which stride wins at a fixed positive rate? | For sufficiently large budgets it is one below a rate near 1.147479795 and two above it. The transition of the optimal heights to a two-cycle occurs later, near 3.830016096. | 147–150, 175–200 |
| What happens at the first threshold itself? | The leading terms tie. A cubic comparison selects stride one at even budgets and stride two at odd budgets, eventually. Two distinct shifts govern the nearby decisions for prescribed and optimized multipliers. | 203–211 |

For the stride results, the budget is $N=B+K$, including the recurrence seeds. The rate is dimensionless. In the worst-case comparison the taps are optimized separately at each rate and noise width before taking the supremum. The fixed-rate comparisons are asymptotic. The paper does not give a universal starting budget or settle all comparisons between implementations in finite precision.

## Earlier results through version 2.0.0

The [442-page second release](https://github.com/Refacte/periodic-filtering/releases/tag/v2.0.0) incorporates Theorems 1–106. The [first release](https://github.com/Refacte/periodic-filtering/releases/tag/v1.0.0) ends at Theorem 46. The second release added the second displacement at the threshold, finite crossing certificates, independent feedback and finite precision, transition profiles, and the small-mesh expansion of the physical radius.

| Question | Result | Pages |
|---|---|---|
| What controls all logarithmic coefficients? | The slow multiplier of a two-cycle, strict alternation and sharp coefficient growth. | 411–423 |
| What remains after subtracting that logarithm? | A uniform factorial error bound. An initial lower bound of 0.156 for the physical Borel radius. | 424–427, 433–435 |
| How many terms of the derivative expansion should be kept? | Exact worst-case error and asymptotically optimal depth for the specified family of truncations. | 431–432 |
| Does the regular series converge? | A separate example has radius zero. Two tests for physical divergence are proved. The contour argument in Theorem 125 subsequently proves physical divergence. | 428–429, 436–441 |

See the [proof guide](proofs/README.md) and [literature comparison](proofs/Literature106.md). Section 438 credits the scalar resonance invariant and related asymptotic theory. The explicit physical exponential rate leaves the numerical prefactor and the onset of the estimate unspecified.

## Reproduce the calculations

From the repository root, the following commands use Python 3 and the standard library.

```sh
cd computations
python -B -S tie91.py
python -B -S reproduce.py -j 2
```

The first command checks the cubic signs and shift bounds. The second runs the standard-library checks against the included transcripts. The [computations guide](computations/README.md) also describes seven optional numerical examples, including a high-precision direct solution at the threshold. The [Lean companion](lean/README.md) includes 248 regular modules, 48 supplementary source files and 2,154 distinct declaration reports, with a pinned mathlib revision. In that directory alone, 32 of 387 numbered results have complete abstract matches, 254 have verified components and 101 have related checks. With the addendum, the complete abstract matches rise to 33. This is partial formal coverage. It leaves the physical interpretation, analytic arguments and numerical enclosures to be checked separately.

For the expanded verification, install the dependencies in [the computation guide](computations/README.md) and run `python -B check_all.py` inside computations. This replays 350 transcripts, including all 293 from version 3.0.0. The extended cutoff stress test is a separate diagnostic.

To rebuild the paper, run pdfLaTeX three times from the paper directory.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The release includes the [paper](https://github.com/Refacte/periodic-filtering/releases/download/v4.0.0/periodic-filtering-v4.0.0.pdf), a [complete source and verification bundle](https://github.com/Refacte/periodic-filtering/releases/download/v4.0.0/periodic-filtering-v4.0.0.zip), the [standalone Lean addendum](https://github.com/Refacte/periodic-filtering/releases/download/v4.0.0/periodic-filtering-lean-addendum-v4.0.0.zip), and [SHA-256 checksums](https://github.com/Refacte/periodic-filtering/releases/download/v4.0.0/SHA256SUMS.txt). To check the signed release and the downloaded bundle, run these commands in the download directory with GitHub CLI.

```sh
gh release verify v4.0.0 -R Refacte/periodic-filtering
gh release verify-asset v4.0.0 periodic-filtering-v4.0.0.zip -R Refacte/periodic-filtering
gh release verify-asset v4.0.0 periodic-filtering-lean-addendum-v4.0.0.zip -R Refacte/periodic-filtering
```

## Status and citation

This is a preprint for independent scrutiny. It has not been peer reviewed. OpenAI Codex assisted with mathematical development, computation, drafting and literature searches. Numerical diagnostics are distinguished from the interval certificates.

Henry Shin. *Sharp relative bounds for recursive low-pass filtering on periodic grids*. Research preprint, version 4.0.0, 2026. [Versioned release](https://github.com/Refacte/periodic-filtering/releases/tag/v4.0.0).
