# Which order should be tested first?

The previous forecast of 234 used just the constant log multipliers. Theorem 142 compares the **next asymptotic term** with the first on the negative side. Its relative size at 234 exceeds 2.48. Including that term and omitting all others predicts a crossing at 232. The higher-order experiment below suggests 230. None of those integers is certified as the actual index.

## Reproduction

The rows in [diag114-20](../computations/diag114-20.txt), [diag114-28](../computations/diag114-28.txt) and [diag114-34](../computations/diag114-34.txt) were generated in the [computations directory](../computations/README.md) with Python 3.12 and python-flint. Use the indicated arguments of [harmonic114](../computations/harmonic114.py).

    python -B harmonic114.py 20 99 180 8 640 4
    python -B harmonic114.py 28 125 285 9 820 4
    python -B harmonic114.py 34 139 395 10 820 4
    python -B model114.py
    python -B compare114.py

The first three experiments use respectively 20, 28 and 34 retained terms, different chart lengths, different half-lengths and different sampling heights. They use four phases, midpoint arithmetic and no validated tail. The short physical coefficients used in the position jets start from the same earlier finite proposals. The outputs do not represent independent enclosures. The fourth program checks numerical agreement of the overlapping negative-endpoint estimates within a relative tolerance of one part per million, then runs the truncation and amplitude sensitivity tests. The fifth program treats the last 34 rows as defining exact rational inputs to an explicit comparison sequence, using rational bounds for pi. This last step needs no accuracy claim about the generation of those inputs. See [the model transcript](../computations/model114.log) and [the rational checks](../computations/compare114.log).

## Truncating the factorial side

Using the formulas in Section 557 gives the following ratios of the positive factorial model to the competing geometric magnitude. Only the **first** relative correction on the negative side comes with the new analytic certificate. Higher corrections in this table are estimates.

| Terms | First predicted crossing in 190–300 | Ratio at 229 | At 230 | At 233 | At 234 |
|---:|---:|---:|---:|---:|---:|
| 1 |234|0.02228|0.05255|0.70791|1.69901|
| 2 |232|0.07893|0.18561|2.47737|5.92750|
| 4 |231|0.27771|0.64926|8.51848|20.26735|
| 8 |230|0.65526|1.51915|19.44675|45.89805|
| 16|230|0.81620|1.88265|23.75160|55.80036|
| 24|230|0.82044|1.89188|23.84998|56.01890|
| 34|230|0.82049|1.89200|23.85108|56.02125|

The fixed amplitude .0485 is a rounded extrapolation from the earlier low-order diagnostics, chosen here as a reference. The original 60th-order fit used about .04715. At 34 terms both choices give the same integer. With \(G_n=C R^{-n}n^{-3/2}\), equality of the two model terms at 229 would require \(C\simeq .03979\), at 230 about .09176, at 233 about 1.157 and at 234 about 2.717. Varying \(C\) from .04 to .06 preserves the predicted transition. Other exponent choices or contributions from other singularities can change this picture. The model tests neither bound the analytic remainder nor establish a decomposition of the physical solution.

## What would actually settle it?

A successful test of \(B_{233}<0\) would refute **least index** 234 even without a proof of permanence from 233. A test of \(B_{233}>0\) would leave 234 possible. The more stringent proposed index 230 would require \(B_{229}\ge0\) together with the eventual phase at every index from 230 onwards. The inequalities in Section 557 use a strict sign at 229. A later zero can also defeat a predicted least index.

Theorem 143 reduces the whole question to approximation of a single analytic function in a boundary norm. Low modes may be chosen freely. The normalization of the leading amplitudes is essential. A nonzero error there would leave a constant-size error in the high derivative coefficients, making the square sum infinite. The finite fitted logarithmic corrections have no such restriction. Removing the exact leading terms makes the remaining derivative coefficients square-summable regardless of the accuracy of the other fitted terms. The model series is well-defined and explicit. For \(j\ge1\) its factorial summands can be evaluated using
\[
 \frac{(k-1-j)!}{k!}=\frac{1}{j!}\int_0^1 v^{k-j-1}(1-v)^j\,dv .
\]
Summing the geometric tail from \(k=34\) under this integral gives an alternative to large factorials. The geometric model contributes an entire function on the Borel side by the ratio test.

The norm test is sufficient and can be stronger than necessary. A pointwise comparison need not pay for errors of both signs in aggregate. If the stronger distance budget fails, first check the single coefficient at order 233 or isolate finitely many exceptional modes before applying a new norm test. A prospective validation should approximate the boundary trace by the analytic representation in Sections 512, 539, and the intervening compact arcs, with logarithmic end pieces integrated separately. It must bound the remainder independently. Computing the norm by presuming the signs at the unobserved indices would be circular.

## Why the numerical pattern alone cannot prove a transition

Adding \(c\,t^{232}\) to a derivative Borel germ preserves the endpoint logarithmic multipliers, all their slopes and every coefficient before order 233. It changes the physical-series coefficient at 233 by \(232!\,c\). Such an alteration need not respect the physical recurrence. It demonstrates the need for actual control of the analytic contribution from that recurrence even if the local singularity analysis were perfect.
