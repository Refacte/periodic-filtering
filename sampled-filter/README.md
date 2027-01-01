# How many states does a sampled filter need? Sharp minimax rates on periodic grids

**Henry Shin · Preprint v6.1.0 · 1 January 2027**

[Read the paper](Article.pdf) · [State bounds](paper/states.tex) · [Benchmark](benchmark/README.md) · [Finite prefix checks](benchmark/Prefix.md)

## Start on page 22

For a fixed continuous two-pole filter, take three samples every period of length h = 1/B, keep B past vectors, and update a stable linear state once per period. Corollary 9 compares two schedules at the same noise level. Each is benchmarked against unrestricted recovery using its own samples, including nonlinear recovery.

| Lag phases | Unrestricted error | Extra error for fixed d ≥ 2 | States for extra error O(h⁶) |
| --- | --- | --- | --- |
| 0, 1/20, 2/5 | Θ(h²) | Θ(h⁴) | Θ(B^(2/3)) |
| 0, 1/3, 2/3 | Θ(h²) | Θ(h⁶) | Two suffice |

The noise amplitude follows the specified quadratic law with a cubic correction. Theorem 8 proves the threshold by lower and upper estimates with absolute constants. The two estimates resolve the error down to order h⁶. This is an exact-arithmetic, full-history statement for a fixed allocation of sample delays and linear states. It does not classify all nonuniform grids or give a finite-precision guarantee.

Theorem 1 addresses a distinct measure of complexity. Its stride-B recurrence allows independent initial data on different residues. Theorem 4 gives an explicit capped tail and a single finite solve. Section 7 reports finite costs for those designs. The table in Section 7 does not measure the growing-state algorithm of Section 6.

## Reproduce the paper and checks

Build with pdfLaTeX and a current TeX distribution with Latin Modern and microtype. Use an empty build directory if desired. Run the following commands from the package root.

~~~sh
cd paper
pdflatex -no-shell-escape -halt-on-error article.tex
pdflatex -no-shell-escape -halt-on-error article.tex
pdflatex -no-shell-escape -halt-on-error article.tex
cd ..
~~~

The replay environment used Python 3.12.14, NumPy 2.3.5 and python-flint 0.9.0. Keep assertions enabled. The first three scripts need only the standard library. The fourth uses NumPy and is a numerical diagnostic. The benchmark checks use the stored proposals and require no optimizer.

~~~sh
python -B paper/algebra.py
python -B paper/offsets.py
python -B paper/stream_index.py
python -B paper/check_states.py
cd benchmark
python -B check.py
python -B local_excess.py --check
python -B stream.py .
~~~

* The algebra and offset scripts check local expansions and rational inequalities. The indexing script tests exact rational examples with feedthrough at the last delay, repeated poles and diagonal realizations.
* The state diagnostics test 384 triangular matrices and 84 positive convolution examples. Their floating-point samples illustrate estimates in the proof. The state theorem is proved analytically.
* The benchmark contains 102 certified risk intervals, seven minimax brackets, 15 local solve bounds and a chronological check at 639 outputs. See the linked instructions for interval arithmetic, dependencies and regeneration limits.

## Version history and rights

This standalone edition extends [the earlier article](https://github.com/Refacte/periodic-filtering/releases/tag/v6.0.0) with uniformity in the integer noise width, the state theorem and the common-filter comparison. The earlier release retains the extended notes and partial Lean formalization. The new state theorem and comparison have no Lean verification in this release. The paper credits AI assistance and is a preprint for independent review.

The preprint is © 2027 Henry Shin, available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This notice applies to the manuscript. No additional software license is granted here.

[Release and checksums](https://github.com/Refacte/periodic-filtering/releases/tag/v6.1.0)
