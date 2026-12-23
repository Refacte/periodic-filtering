# Sharp relative bounds for recursive low-pass filtering on periodic grids

**Henry Shin · Research preprint · Version 1.0.0 · 23 December 2026**

[Read the paper](periodic-filtering.pdf) · [Computational certificates](computations/README.md) · [Lean verification](lean/README.md) · [Release files](https://github.com/Refacte/periodic-filtering/releases/tag/v1.0.0)

How much accuracy is lost when a filter has only a finite window of freely chosen taps, followed by a recurrence? The paper studies minimax recovery of a continuous-time low-pass output from noisy samples. Sampling times can be irregular within a period. The target can be a positive mixture of exponential kernels.

The comparison removes the unavoidable noise floor from both risks. A general finite construction has a uniform relative guarantee. For one exponential kernel on the integer grid, the optimal stride can be analyzed more precisely.

## A guide to the results

| Design question | Result | Pages |
|---|---|---|
| How many samples are needed for near-optimal recovery? | Independent windows give relative loss of order $1/B$. Matching overlapping targets improves the upper bound to order $1/B^2$. | 1–31 |
| Can assembled rules be checked without a long explicit tail? | Compressed price bounds and examples for noisy multiscale banks. | 32–65 |
| Which stride minimizes the worst relative excess? | Stride one wins at every positive last-free-lag budget. For every competitor the worst excess is at least 1.20 times the prescribed stride-one excess, even with an optimized multiplier. | 151–164, 201–202 |
| Which stride wins at a fixed positive rate? | For sufficiently large budgets it is one below a rate near 1.147479795 and two above it. The transition of the optimal heights to a two-cycle occurs later, near 3.830016096. | 147–150, 175–200 |
| What happens at the first threshold itself? | The leading terms tie. A cubic comparison selects stride one at even budgets and stride two at odd budgets, eventually. Two distinct shifts govern the nearby decisions for prescribed and optimized multipliers. | 203–211 |

For the stride results, the budget is $N=B+K$, including the recurrence seeds. The rate is dimensionless. In the worst-case comparison the taps are optimized separately at each rate and noise width before taking the supremum. The fixed-rate comparisons are asymptotic. The paper does not give a universal starting budget or compare implementation costs in finite precision.

## Reproduce the calculations

From the repository root, the following commands use Python 3 and the standard library.

```sh
cd computations
python -B -S tie91.py
python -B -S reproduce.py -j 2
```

The first command checks the cubic signs and shift bounds. The second runs the standard-library checks against the included transcripts. The [computations guide](computations/README.md) also describes seven optional numerical examples, including a high-precision direct solution at the threshold. The [Lean companion](lean/README.md) has 77 modules and 661 declaration checks, with a pinned mathlib revision. The analytic proofs and the Python interval calculations have only partial formal coverage.

To rebuild the paper, run pdfLaTeX three times from the paper directory.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The release includes the PDF, a complete source and verification bundle, and SHA-256 checksums. To check the signed release record with GitHub CLI, run

```sh
gh release verify v1.0.0 -R Refacte/periodic-filtering
```

## Status and citation

This is a preprint for independent scrutiny. It has not been peer reviewed. OpenAI Codex assisted with mathematical development, computation, drafting and literature searches. Numerical diagnostics are distinguished from the interval certificates.

Henry Shin. *Sharp relative bounds for recursive low-pass filtering on periodic grids*. Research preprint, version 1.0.0, 2026. [Versioned release](https://github.com/Refacte/periodic-filtering/releases/tag/v1.0.0).
