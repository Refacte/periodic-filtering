# Supporting calculations and proofs

## Theorems 107–335

Under the paper's physical and analytic assumptions, the ordinary power series for the regular part has **radius zero** and its derivative Borel transform has **radius $2\pi^2$**. For the finite sign comparison, the numerical enclosures also require the specified interval calculations and execution assumptions. The signed coefficients $(-1)^n B_n$ are negative at $n=229$ and positive from $n=230$ through $308$. The interval at $309$ contains zero. Permanent onset is either $230$ or at least $310$.

* [Physical divergence](Checks109.md), [Borel radius](Checks110.md) and [two-endpoint analysis](Checks111.md). The [effective alternation bound](Checks112.md) must be read with the [correction to Theorem 137](Checks113.md).
* [Finite sign change at 230](Checks122.md), [the first full grid with corrections](Mixed128.md), [complete refinement](Progress129.md) and [the stationary block test](Progress130.md).
* [Theorems 311–323](Checks132.md) with reviews of the [stationary argument](StationReview132.md), [moment bounds](MomentReview132.md), [block argument](BlockReview132.md) and [grid through 278](RefinedReview132.md).
* The final group, Theorems 324–335, uses the [tangent calculation](TangentReview132.md), [fixed-order response](TrialReview132.md), [uniform remote estimate](Uniform132.md), [finite radii](RadiiReview132.md) and [grid through 308](Progress132.md). The uniform tail estimate is asymptotic. It does not settle the finite range of the signed response.
* [Computation and replay instructions](../computations/README.md) · [Lean scope](../lean/README.md) · [Statement map](../lean/StatementMap.csv) · [Related work](Literature112.md).

## Original texts cited by line number

These three earlier sources are preserved for comparison only. Use the reviewed text in [main.tex](../paper/main.tex) for the statements and proofs. In particular, Theorem 137 requires the additional condition explained in [the review](Checks113.md).

| Historical source | Reviewed source in the paper |
|---|---|
| [Effective112.tex](Effective112.tex) | [Revised113.tex](../paper/Revised113.tex) |
| [Further115.tex](Further115.tex) | [FurtherReviewed116.tex](../paper/FurtherReviewed116.tex) |
| [Stationary117.tex](Stationary117.tex) | [StationaryReviewed118.tex](../paper/StationaryReviewed118.tex) |

## Guide to the individual reviews

The review numbers below identify stages of the calculation. Intermediate figures, open questions and statements about the first undecided order refer to the particular bounds used at that stage. Later estimates and corrections in the [paper](../periodic-filtering.pdf) take precedence. Source references count lines in the corresponding modules. Run numerical commands from the [computations directory](../computations/README.md) unless specified otherwise.

* [107 · Transport and growth of the regular expansion](Checks107.md)
* [108 · A zero-radius test and its limitations](Checks108.md)
* [109 · The first complex return](Checks109.md)
* [110 · The exact Borel radius](Checks110.md)
* [111 · The two singularities and the coefficient law](Checks111.md)
* [112 · An effective alternation bound](Checks112.md)
* [113 · An extra hypothesis for Theorem 137](Checks113.md)
* [114 · Finite bounds on the sign transition](Checks114.md)
* [115 · Endpoint estimates and a finite prefix](Checks115.md)
* [116 · Energy, derivative and grid comparisons](Checks116.md)
* [117 · A direct stationary bound](Checks117.md)
* [118 · Transposed recurrences and terminal data](Checks118.md)
* [119 · Recovering the terminal derivatives](Checks119.md)
* [120 · The finite replacement](Checks120.md)
* [121 · Stationary solutions on a complex mesh disk](Checks121.md)
* [122 · A finite sign change at order 230](Checks122.md)
* [123 · Subsequent terms of the sign test](Checks123.md)
* [124 · The one-sided excursion bound](Checks124.md)
* [125 · Differences, moments and jets](Checks125.md)
* [126 · Adverse moments and primitive jumps](Checks126.md)
* [127 · The angular test and two pilot paths](Checks127.md)
* [128 · A full grid with partial refinement](Checks128.md)
* [129 · Refinement at all nodes](Checks129.md)
* [130 · A stationary reduction and a block criterion](Checks130.md)
* [131 · A tighter comparison through order 278](Checks131.md)
* [132 · The signed response and the comparison through order 308](Checks132.md)

## Earlier results through Theorem 106

The [paper](../periodic-filtering.pdf) gives the statements, notation and principal arguments. The supplements here include longer proofs and line-by-line checks. Number suffixes identify the research iteration in which a file was introduced. Historical questions in earlier supplements can be resolved later in the manuscript. For example the alternating sign observation in Section 405 is resolved by Theorem 97.

* [Theorem 96](Identity-review105.md) and the [two-cycle calculation](Cycle104.md).
* [Theorem 97](Wiener-review105.md) and the [all-orders sign proof](Signs104.md).
* [Theorems 98 and 99](Shape-review105.md) and [Theorem 102](Sharp-review106.md).
* [Theorem 100](Regular105.md) and [Theorem 103](Regular-review106.md), including the explicit asymptotic constants in Part IV.
* [Theorem 101](Model105.md), [Theorems 104 and 105](Model-review106.md) and [Theorem 106](Ray106.md).
* [Research context](Literature106.md) and [computations](../computations/README.md).

Grid100.tex and Context73.tex preserve historical source references. The active manuscript is built from [main.tex](../paper/main.tex). Source line references use the working filenames and include blank lines. Formatting and disclosure edits can shift line numbers in the public edition. The author used OpenAI Codex for mathematical development, review, writing, and computation. These are author checks, independent of other derivations where indicated, and have not been peer reviewed.
