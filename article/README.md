# Sharp relative minimax rates for recursive filters on periodic and uniform grids

**Henry Shin · Numerical analysis · 30 December 2026 · Review draft**

[Article PDF](Article.pdf) · [LaTeX source](paper/article.tex) · [Benchmarks](benchmark/README.md) · [Prefix verification](benchmark/Prefix.md) · [Formal supplement](Lean-guide.md)

Theorem 1 gives matching worst-case powers for two poles and fixed recurrence degree. Theorem 4 builds a uniform-grid filter with one finite design optimization and an explicit tail. For rates up to 1/4 its cap leaves the nominal tail height unchanged from offset three onward, and offset two fails at every such rate once $k\ge8$. For all positive rates [the exact uniform table](Notes/Offsets.md) has two transitions. See [finite windows](Notes/Drift.md) for the rate-dependent classification and the approach to the first transition. The all-budget proof constant is intentionally conservative. [The clipping note](Notes/ClipDepth.md) gives a separate sharp threshold for arbitrary positive finite densities on the integer grid. Proposition 6 constructs two lower-bound examples allowing the recurrence coefficients to depend on the instance. Section 6 compares stated designs in the steady full-history model. No startup or floating-point implementation guarantee follows from that comparison.

## Accelerated inversion and sharp zero counts

[Theorems 57–61](Notes/Swift.pdf) continue [Theorems 51–56](Notes/General.pdf). Use [brisk.py](Notes/brisk.py) for the certified secant method and [ladder.py](Notes/ladder.py) for the exact table. The higher asymptotic speed of [blocked.py](Notes/blocked.py) concerns the theoretical fast arithmetic model. The ordinary recurrence was faster at all measured table sizes. Sections 4 and 5 bound the zeros of polynomials on the periodic curve, including repeated nodes and the departure of the last phase from an exact reflection.

~~~python
from fractions import Fraction
from brisk import brisk, order, compressed
l, u = brisk(Fraction(4,3), 80000, 400)
assert u/l - 1 <= Fraction(1, 2**400)
~~~

Run in Notes with Python 3.10 or later and assertions enabled. The last three checks use python-flint. An optional cold timing comparison is in [briskbench.py](Notes/briskbench.py). [sharpzeros.py](Notes/sharpzeros.py) performs the shifted-grid interval solves, including the repeated-node test. See [TeX](Notes/swift.tex), [text](Notes/Swift.md) and [formal scope](Lean-guide.md).

~~~text
python -B ladder.py
python -B brisk.py
python -B blocked.py
python -B gridstress.py
python -B sharpzeros.py
~~~

## Certified inversion at every order

[Theorems 51–56](Notes/General.pdf) follow the [cubic estimate](Notes/Third.pdf). A polynomial for the divided residual controls the central orbit by its total displacement. The resulting program returns a rational interval for the inverse escape rate at any requested accuracy. Section 5 tests all 70 monomials through degree four in the periodic corrections. Section 6 gives formulas at every fixed order. See [TeX](Notes/general.tex), [source text](Notes/General.md) and [Lean coverage](Lean-guide.md).

~~~python
from fractions import Fraction
from bridge import bridge, order, compressed
low, high = bridge(Fraction(4,3), 1000000, 72)
assert high/low - 1 <= Fraction(1, 2**72)
lo, hi = order(1, 10000, 4)
assert hi/lo - 1 <= Fraction(1, 10000**11)
a, c, exponent = compressed(Fraction(7,5), 10**80, 104)
~~~

Use Python 3.10 or later in Notes with assertions enabled. The last two commands use python-flint. The optional timing experiment is [bridgebench.py](Notes/bridgebench.py). It includes the earlier direct algorithms and can take several minutes.

~~~text
python -B bridge.py
python -B revert.py
python -B fourth_bounds.py
python -B modes.py
python -B signcheck.py
~~~

The analytic remainder and bit bounds are in the supplement. The exact-arithmetic and ball computations have distinct roles. The finite Fourier determinants and the 70-zero example depend on the latter.

## The third phase coefficient and a ninth-order window

[Theorems 47–50](Notes/Third.pdf) give the cubic coefficient, its sharp absolute bound and a certified inverse enclosure. Equation (3) includes the new term at order six. The six-function determinant shows why it cannot be built as a linear combination of the earlier corrections even after admitting the square of the first. The new supplement also clarifies the quadratic notation in [Theorem 44](Notes/Sharp.pdf). See [TeX](Notes/third.tex), [text](Notes/Third.md) and [Lean coverage](Lean-guide.md).

Run from Notes with Python 3.10 or later, assertions enabled, and python-flint for the first three commands. The fourth command uses only the standard library.

~~~text
python -B fourth.py
python -B phase3.py
python -B thirdwave.py
python -B ninth.py
~~~

~~~python
from fractions import Fraction
from ninth import ninth
low, high = ninth(Fraction(4,3), 10000)
~~~

The enclosure concerns the inverse escape rate. The relative-width bounds do not measure running time or downstream modelling error. The earlier windows remain available.

## The optimal constant in the inverse phase bound

[Theorems 43–46](Notes/Sharp.pdf) replace the allowance 11000 in [Theorem 41](Notes/Jet.pdf) by the exact supremum, strictly below 0.086324. A signed estimate gives a seventh-order enclosure. The new supplement has a computer-assisted proof and includes the analytic errors of every finite truncation used for its uniform constants. See [TeX](Notes/sharp.tex), [proof text](Notes/Sharp.md), [arithmetic](Notes/phaseorder.py) and [formal scope](Lean-guide.md).

Run the following from Notes with Python 3.10 or later and assertions enabled. For the proof checks install python-flint (checked with 0.9.0). The algorithm itself uses the standard library.

~~~text
python -B phasewave.py
python -B phaseguard.py
python -B phaseorder.py
~~~

~~~python
from phaseorder import window
low, high = window(1, 10000)
low5, high5 = window(1, 10000, order=5)
~~~

Use solve in phasefast.py for a user-selected bit target. The new windows are optional and have not replaced the existing algorithm. Width comparisons do not establish timing advantages. The earlier supplements and their original constants are retained below.

## Higher corrections to the inverse phase

[Theorems 38–42](Notes/Jet.pdf) identify two more terms, distinguish the new oscillation by a rational determinant, and give a uniform expansion to every fixed order. The explicit finite bound gives an optional fifth-order interval. [Theorems 33–37](Notes/Phase.pdf) keep the original cubic method with clarified endpoints, trial counts and proof details. The separate phase analysis extends the small-target inversion of the binary supplement. It leaves the main article unchanged.

Use Python 3.10 or later in Notes. Run `python -B jet.py` with assertions enabled to reproduce the exact rational tests. See [implementation](Notes/jet.py), [LaTeX](Notes/jet.tex), [text](Notes/Jet.md) and [formal coverage](Lean-guide.md).

~~~python
from fractions import Fraction
from jet import coefficient, jetwindow
lo, hi = coefficient(Fraction(3,2))
wlo, whi = jetwindow(1,10**6)
~~~

The optional interval does not request a bit target. Use solve in phasefast.py for user-selected accuracy. The explicit constant 11000 is conservative. No claim of faster wall time in general. The following entries document earlier checkpoints.

## Inverse phase and certified integer jumps

The [seven-page phase supplement](Notes/Phase.pdf) gives a uniform expansion, an exact certificate for a nonconstant periodic term and a narrower inverse window. The [revised inversion proof](Notes/Inverse.pdf) supplies the missing endpoint implication in (10) and the squared growth estimate after escape. The earlier solver and all previous tests are preserved. See [phase source](Notes/phase.tex), [proof text](Notes/Phase.md), [phase solver](Notes/phasefast.py), [checker](Notes/phaseaudit.py) and the [formal guide](Lean-guide.md).

Run the following in Notes with Python 3.10 or later. The solver uses standard-library integer and rational arithmetic. The independent checker also uses python-flint.

~~~python
from fractions import Fraction
from phasefast import profile, solve, risk
a, c = profile(Fraction(3, 2), 64)
l, u, e = solve(1, 10000, 20)
l0, u0, e0, h = risk(Fraction(1, 2**64), 10000, 32)
~~~

Keep the returned binary exponent separate. Run `python -B phaseaudit.py` with assertions enabled for the phase tests. The sufficient cutoff for dispensing with trial orbits is cubic in the normalized exponent. The phase evaluator still performs short auxiliary recursions. The term 160p in the physical log width remains. Earlier descriptions below refer to earlier editions.

## Computing the inverse when the bias is small

The [nine-page supplement](Notes/Inverse.pdf) continues Theorems 24–27. Theorem 28 improves the inverse slope. Theorem 29 allows overlap between adjacent cutoffs and gives an absolute logarithmic error at most 80p. Theorems 30–31 give an algorithm with polynomial bit cost even for an exponent supplied in binary. Theorem 32 identifies the logarithmic shift of the prior and bounds its tail. See [source](Notes/inverse.tex), [proof text](Notes/Inverse.md), [solver](Notes/inverse.py) and [tests](Notes/invcheck.py).

In Notes, use Python 3.10 or later. The solver needs only the standard library. For example, from inverse import inverse, physical and from fractions import Fraction. The call `inverse(Fraction(5,3), 100, 40)` returns l, u, e enclosing the inverse at (5/3) times two to the power minus 100 between l and u times two to the power e. The call `physical(Fraction(1,2**64), 8, 80)` returns the same format plus the cutoff, for the risk gap divided by the square of the smaller probability. Its log width includes the 160p modeling allowance. Keep the returned exponent separate. The phase bound in (10) permits zero orbit steps for sufficiently small targets at a given precision. The default mode tries to limit the cost of interpolation. A polynomial worst-case bound gives no practical speed guarantee.

To reproduce the independent checks run `python -B invcheck.py` in Notes with python-flint and assertions enabled. The [formal supplement](Lean-guide.md) distinguishes the proven orbit and certification results from the arithmetic assumptions. Earlier descriptions below refer to earlier editions.

## Rare binary errors and effective length

The [nine-page supplement](Notes/Rare.pdf) continues the [binary experiment](Notes/Binary.pdf). Theorem 24 gives the expansion at every fixed order with uniform constants as the effective length diverges. Theorem 25 supplies a different approximation for every length when the smaller probability is sufficiently small. Theorem 26 gives the complete crossover and the sharp rates of the two formulas. Theorem 27 describes the least favorable priors. See [source](Notes/rare.tex), [proof text](Notes/Rare.md) and [92 comparisons](Notes/rarecheck.py). Run python -B rarecheck.py in Notes with python-flint and assertions enabled. The printed scaled gap is for orientation. The outer integer endpoints enclose the logarithmic errors in millionths.

The [formal supplement](Lean-guide.md) now includes a uniform finite inequality for the actual risk and a proof of a short decimal enclosure for the infinite series in Theorem 23. The full asymptotic arguments remain written proofs. The original paper and all twelve preceding supplements are preserved.

## A finite minimax rule and its boundary correction

The [8-page supplement](Notes/Binary.pdf) gives an exact estimator for an integer observed with one additive binary error of known probability. Theorems 20–23 include a complete expansion to arbitrary fixed order for fixed bias, and a positive coefficient proving sharpness of the fifth-order error in Theorem 14 of [the preceding supplement](Notes/Acceleration.pdf). Read [the source](Notes/binary.tex) or [the proof text](Notes/Binary.md). The earlier 20-page article and eleven supplements are preserved.

From Notes run python -B Binary.py, python -B phasecheck.py and python -B fifth.py using the Python standard library. Keep assertions enabled. The rational checks bound finite risks and the fair coefficient. Fitted asymptotic coefficients are diagnostics. The proofs do not assume convergence of the formal series. See the [formal guide](Lean-guide.md) for the scope of the new kernel-checked results. Start with BiasValue.finite_game and RowEssential.sharp.

## Sharp balance costs and accelerated certificates

Read the [eleventh supplement](Notes/Acceleration.pdf) with [the sparse problem](Notes/Sparse.pdf). Theorems 12–14 give a directed price bound and an exact finite correction norm. The boundary law includes a transition problem and an equivalent minimax problem for one fair bit of noise. Theorems 15–19 address feasible accelerated optimization, a single prefix probe and terminal decay. These extensions retain the original model. They have written proofs and partial formal coverage.

From Notes with the same Python dependencies, run python -B endpoint.py for finite rational brackets, python -B windowtest.py for six records, adaptive search and finite aggregate steps, and python -B tailtest.py for adverse perturbations. The [inputs](Notes/windows.json), [search](Notes/windowfit.py), [aggregate optimizer](Notes/aggregate.py) and [independent gap calculation](Notes/sparsedual.py) use explicit budgets. Reject or increase the budget on failure. The finite gap rate assumes exact steps and fixed data. A half-line result includes two boundary allowances. The field dual_gap alone reports only the local defect sum in that mode. Accepted cell counts exclude retries. The remote rate-13 bank used 16 prefix pairs and 70 suffix cells for a radius below 5.1e-22. All earlier supplements and their original numerical records remain available.

## Sparse dual certificates

Read [the tenth supplement](Notes/Sparse.pdf) with the [source](Notes/sparse.tex) or [Markdown proof](Notes/Sparse.md). Each cell needs two sign moments. Reconstruct one by exact balance and test two quadratic inequalities. The computed losses bound the finite gap. A separate boundary calculation is necessary for half-line claims. Theorem 8 sharpens the soft certificate, Theorems 9 and 10 give finite duality, residual repair and an averaging bound, and Theorem 11 handles physical windows.

Run from this folder with the numerical dependencies below and assertions enabled.

~~~text
python -B Notes/sparsetest.py
python -B Notes/roundcheck.py
~~~

The [verifier](Notes/sparsedual.py) accepts the records in [sparse.json](Notes/sparse.json). The [replay](Notes/sparsetest.py) shows exact inputs, requested tolerances and rejection tests. Use verify(**case, tol='1e-10') for a strict price check, or the gap_tol keyword for a finite gap in normalized units. The default finite mode holds the terminal at zero. The physical flag requires screened coverage and charges the incoming and outgoing errors. Output radii are printed as balls, so use their upper ends. Reported positivity refers only to the named scope. Keep supplied decimal values as strings.

The [path search and averaging code](Notes/sparsepath.py) proposes finite records. A fixed precision or finite budget can fail. The first routine uses inward dyadic bounds. The second requests sweeps squared iterations. Always use the independent final test. Use strengthened=True in soft.verify for the improved bound with both kernels. The [metric tests](Notes/roundcheck.py) exercise the dense algorithm. Very long exponents can still be expensive. The dense driver scales by a common power of two and may encode an exceptional large output as a hexadecimal quotient, identified in its return record.

## Certified adaptive depths

Start with the [ninth supplement](Notes/Adaptive.pdf) and the [uniform recovery theorem](Notes/Uniform.pdf). The new proofs sharpen the worst-case record for 20 bits from 1,460,909 to 37,645 cells. The practical method tests short windows. For two rates 0.001 and 13, at lag 999444760, the checker certifies an absolute error below $10^{-12}$ in 92 cells. One deliberately incorrect face gives an accurate zero approximation to a strictly positive depth. Inclusion at a specified width needs a separate margin.

[Proof](Notes/Adaptive.md) · [TeX](Notes/adaptive.tex) · [Numerical proposals](Notes/adapt.py) · [Verifier](Notes/soft.py) · [Saved certificates](Notes/adaptive.json) · [Regression tests](Notes/adapttest.py) · [Record selection](Notes/guarantee.py) · [Finite optimizer](Notes/cuts.py)

Use Python with python-flint 0.9.0 and mpmath. From Notes, use the following commands with assertions enabled.

~~~text
python -B soft.py adaptive.json
python -B adapttest.py
python -B adapt.py '[[".001",1],[13,1,18743180076]]' 999444760 --tol 1e-7
~~~

In Python, call adapt.attempt(poles,k,tol) for a checked answer, replay inputs and retry history. For each pole use [positive rate, positive amplitude, optional binary exponent] with exact strings for nonintegers. The actual amplitude is multiplied by two to the given integer exponent. Use soft.verify on the returned keyword arguments. A bounded search can raise ValueError without a conclusion. For the slower alternative inspect guarantee.record(poles,k,tol) first, then call guarantee.guaranteed(poles,k,tol,limit) with a chosen cell limit. Passing None allows unrestricted dense storage. It is intentionally a separate call. It can exceed realistic machine resources at demanding tolerances. The dense backend assumes exact rational arithmetic with adequate memory and obeys the same finite hardware limitations as the ball routines. It targets additive accuracy and makes no exact tie decision. The separate locator package remains available for the full set of lags.

## Uniform local depth recovery

The [eighth supplement](Notes/Uniform.pdf) uses a two-cell logarithmic estimate to bound the number of retained cells needed for a specified absolute accuracy. The dimension is $O(1+\log(1/\tau))$ per candidate uniformly over rates, amplitudes, pole count and lag position. A binding tap can reverse the response. The proof brackets the outgoing moment between two values without assuming their order. The bound controls dimension. Conditioning, iteration counts and bit costs still matter.

[Elementary parity and inverse sets](Notes/Sharper.md) · [Constrained pairs](Notes/Logarithmic.md) · [Dimension and example](Notes/Dimension.md) · [Source](Notes/uniform.tex)

The [new example](Notes/paired.py) uses 66 retained positions at lag 999444760 with a different bank from the seventh supplement. It fails the earlier local ratio condition. The optional [proposal generator](Notes/pairfit.py) writes [the suffix trial](Notes/narrow.json) when run. The verifier needs mpmath and python-flint. The generator is unnecessary for replay. The [original constructor](Notes/pattern.py) now accepts one-use iterators. The [tighter schedule](Notes/tighter.py) has a common sufficient width $2^{-14\cdot4^k}$. For the formal scope see [the guide](Lean-guide.md).

## Clipping on the integer grid

The [proof supplement](Notes/Clipping.pdf) gives finite duality and sharp universal widths of $1/16$ for general continuous densities positive in the open interval and $d_*\simeq0.00162029214927$ for the nonincreasing subclass. The latter is sharp even for finite restrictions of two-pole banks. The actual tapered prefixes admit $1/625$ as a sufficient width. Section 5 recovers the exact threshold for an individual record from a single exact solve at width $1/16$. This also characterizes when a nonnegative minimizing filter exists.

[General proof and exact test](Notes/ClipDepth.md) · [Nonincreasing densities](Notes/Monotone.md) · [Tapered prefixes](Notes/TaperDepth.md) · [Supplement source](Notes/clipping.tex)

## Finite exhaustion and negative taps

The [second supplement](Notes/Exhaustion.pdf) gives a uniform finite error of one eighth of the omitted mass, a test for zero clipping based on adjacent first moments and the sharper $3/2000$ sufficient width for tapered prefixes. A single exponential always admits zero clipping. On four untapered cells two poles with **any fixed positive mass split** approach the sharp nonincreasing threshold. The two record types have different endpoints. The sharp tapered constant remains open. The fourth supplement resolves the half-line problem. Section 6 explains how to price an actual trial and when all optimal filters have nonnegative taps.

[Exhaustion](Notes/Exhaustion.md) · [Two-pole proof and examples](Notes/FixedMass.md) · [Moment ratios](Notes/Drop.md) · [Taper](Notes/taper1500.md) · [Prices](Notes/Prices.md) · [Source](Notes/exhaustion.tex)

## When a negative weight is unavoidable

The [third supplement](Notes/Price.pdf) proves that even with the entire past, two poles can force a negative coefficient at lag two. A fixed pair of observations forces an order reversal for every sufficiently accurate rule. For a fixed finite bank, all negative taps are confined to a computable finite prefix, uniformly in the noise level. Every minimax rule has the same Fréchet derivative at zero on bounded observations. The derivative is the unique optimal tap sequence.

With $D=2A$, the least universal half-line clipping width for these banks lies in $(27/40000,28/40000]$, even for two prescribed positive masses. The upper bound uses convexity and does not apply to an arbitrary terminal taper. The supplement also gives the exact error under a budget on total negative weight and proves linear attainment for the infinite record. These results carry no fixed memory budget. The proof guide distinguishes the exact Lean results from the stronger written extensions.

[Fixed observations](Notes/Impulse.md) · [Larger separations](Notes/SixCells.md) · [Linear attainment](Notes/Linear.md) · [Threshold bounds](Notes/ConvexTail.md) · [Uniqueness, finite prefix and derivative](Notes/Gradient.md) · [Only lag two](Notes/OnlyTwo.md) · [Source](Notes/price.tex)

## Sharp half-line threshold and local stability

The [fourth supplement](Notes/Response.pdf) gives the exact universal width $d_c$, between 0.000684016857231876833851 and 0.000684016857231876833852. The noise threshold is $d_c/2$. This supersedes the bracket in the third supplement. The comparison uses convex nonincreasing raw densities. Two poles with any prescribed positive mass split approach the threshold. Each fixed finite exponential bank has strictly smaller cutoff. These statements concern the full integer grid on the half-line with no terminal taper.

All minimax rules agree precisely at data of maximal compatible target diameter. There they have a common first derivative and the remainder is uniformly quadratic, with sharp order. In the moment regime of Section 3.5 even one ordered pair differing only at lag two costs as much as full monotonicity. The stability constants are conservative and depend on the highest active rate. At other possible data an optimal rule can even be discontinuous. In the preceding supplement the affine-exactness sentence in Section 3 assumes a linear rule. In Section 5 the symbol for mass up to the last knot is local to the perturbation argument.

[Stability](Notes/Quadratic.md) · [Boundary problem and two-pole limit](Notes/Flat.md) · [Upper comparison](Notes/Cone.md) · [Source](Notes/response.tex) · [Rational faces](Notes/flat.py) · [Rational comparison](Notes/cone.py)

## One pair and the cost of ordering selected lags

The [fifth supplement](Notes/Lags.pdf) removes the moment hypothesis for a single comparison between two histories. At width $D=2A$, take the unique plateau witness and record where its samples fall strictly below $-D$. Exactly those coordinates must differ to charge the full price of order preservation. The pair can be chosen symmetrically. A row of negative filter coefficients is a different object.

For $N$ rates the largest possible count over banks and widths is $2(N-1)$, attained even at positive noise. Two rates already suffice for a counterexample to the one-coordinate extension. With any prescribed mass split they can move the sole required coordinate to any even lag at least two at each fixed positive subcritical width. The lag-two test itself extends to $R_2\le2400$. With any pole budget the count at width $0<D\le1/2$ is at most the smaller of $2(N-1)$ and $\log_4\log_2(1/D)$, and some bank comes within eleven of that bound. Section 2.4 clarifies the local window and gives a shorter entry argument for the preceding supplement. The examples have extremely separated scales.

[Exact price and support](Notes/Comparisons.md) · [Rank and hierarchy](Notes/PoleCount.md) · [Sharp constructions](Notes/Separated.md) · [Uniform count](Notes/ScaleCount.md) · [Source](Notes/lags.tex) · [Independent checks](Notes/blocks.py)

## A smaller error and a certified locator

The [sixth supplement](Notes/Locator.pdf) improves eleven to **strictly below two**, uniformly in both the pole budget and the positive width through $1/2$. This is the best integer error bound. It also gives exact counts on alternating closed ranges of widths. The sharp real constant and the remaining transition widths beyond the first are open. The construction prescribes cell moments directly.

[Construction](Notes/Two.md) · [Search and verification](Notes/Locate.md) · [Residual proof](Notes/Residual.md) · [Source](Notes/locator.tex) · [Python verifier](Notes/locate.py) · [Eleven boxes](Notes/lagboxes.json)

The screen finds at most $4(N-1)$ candidates by bisection in the moment shares. The theorem counts the differing sample coordinates of a full-price comparison. The implementation verifies a proposed subset from strict sign tests at corners. A certified lower bound must exceed $D$ to force inclusion. Unresolved indices must be kept separate. Here are three runs on a single two-rate bank with a stored 51-cell certificate.

~~~sh
python -B Notes/locate.py --case 11 --width 1e-17
python -B Notes/locate.py --case 11 --width 1e-16
python -B Notes/locate.py --case 11 --width .0005
~~~

The required lists are [2, 4], [4] and []. For custom input use --input bank.json --width .0001 --screen with a JSON object such as {"poles":[["0.001","2"],["43","1",149]]}. A row gives a positive natural exponential rate, a positive amplitude and an optional integer multiplying the amplitude by that power of two. Use exact decimal or fraction strings. Repeated rates merge. Drop --screen to use a supplied box, or try --fit 51 for a numerical proposal with NumPy and SciPy. The separate [high precision proposal](Notes/twobox.py) uses mpmath. No proposal engine is needed to check the stored boxes. An inconclusive proposal or exhausted precision can leave candidates undecided. For distant lags the search can be cheap even when constructing a prefix certificate is impractical. The independent exhaustive residual procedure has a finite accuracy guarantee in the proof and is not implemented here.

## Which sets of lags are possible?

The [seventh supplement](Notes/Support.pdf) classifies the possible sets. Every lag must be a positive even integer. Every finite subset of those positions occurs, even at sufficiently small positive width. Split the set into runs with step two. A run of length $l$ costs $\lceil l/2\rceil$ poles, with one additional shared background pole. This minimum is exact. A set of size $k$ can be realized throughout $0\le D\le 2^{-16\cdot4^k}$ regardless of positions. The separate count approximation now has uniform error at most $2-\log_4(128/127)$. The optimal real constant remains open.

[Even-lag invariant](Notes/Parity.md) · [Prescribed sets](Notes/Sets.md) · [Improved count](Notes/Slack.md) · [Fast gaps](Notes/Fast.md) · [Local verification](Notes/Window.md) · [Pair sensitivity](Notes/FastPrecision.md) · [Source](Notes/support.tex)

The [compressed verifier](Notes/gap.py) uses the original screen, discards odd lags and checks direct bounds or local windows with incoming boundary enclosures. The [records](Notes/remote.json) have four cases. The first two verify a single remote site using 42 or 54 cells. The third verifies two widely separated sites with direct bounds and no solved cells. The fourth combines a direct estimate with the 42-cell window. The optional [Newton solver](Notes/gapfit.py) generates candidate boxes for these transitions. Its proposals are checked from scratch. The verifier needs python-flint. The optional high precision solver also uses mpmath.

~~~sh
python -B Notes/gap.py --case 2 --width .000683118113701
python -B Notes/gap.py --case 3 --width 0
python -B Notes/gap.py --case 4 --width .0006
python -B Notes/pattern.py 2 4 1002 1004 1006
~~~

The first command certifies inclusion of lag 999444760. The third-case result is [1002, 999444760], and the fourth-case result is [999444760]. The last command emits a constructive bank in an exact symbolic format. Each pair [L,A] specifies the component $2^{A-Lt}/\int_0^1v2^{-Lv}\,dv$ before global normalization. This differs from the natural-rate numerical input to gap.py. No conversion or numerical solve is needed for the existence result.

All successful decisions concern strict plateau depths at width $D=2A$ in the half-line problem. Intervals can leave a comparison unresolved. An unsuccessful box is inconclusive. The proof of arbitrary accuracy in the remote example uses specific tail and support hypotheses, and the number of cells in a useful box may vary. No general complexity guarantee for finding short certificates or deciding ties is claimed. The previous supplement and tests are retained unchanged.

[TheoremFour](lean-risk/TheoremFour.lean) proves the quartic comparison against arbitrary estimators on the original noisy half-line samples and existence of an exact minimizing prefix. The offset clauses are checked separately. The [guide](Lean-guide.md) distinguishes complete results from supporting lemmas and written arguments.

## Reproduce the evidence

Use Python 3.12 with python-flint 0.9.0 and assertions enabled. In a fresh extraction run the following commands. They use the supplied proposals. No LP solve is required.

~~~sh
python -B paper/algebra.py
python -B paper/offsets.py
python -B Notes/drift.py
python -B Notes/cliptest.py
python -B Notes/monotone.py
python -B Notes/taperdepth.py
python -B Notes/two_poles.py
python -B Notes/taper1500.py
python -B Notes/sixcell.py
python -B Notes/convextail.py
python -B Notes/flat.py
python -B Notes/cone.py
python -B Notes/blocks.py
python -B Notes/two.py
python -B Notes/residual.py
python -B Notes/locator_check.py
python -B Notes/faces.py
python -B Notes/parity.py
python -B Notes/pattern.py
python -B Notes/slack.py
python -B Notes/fast.py
python -B Notes/precision.py
python -B Notes/gapcheck.py
python -B Notes/lookahead.py
python -B Notes/tighter.py
python -B Notes/scalars.py
python -B Notes/dimension.py
python -B Notes/paired.py
cd benchmark
python -B check.py
python -B local_excess.py --check
python -B table.py
python -B stream.py .
~~~

The first command checks the local profile algebra. The next three check the transition brackets and the constant, an independent set of finite-window brackets and 669 examples in the clipping note. The two further checks cover 34 nonincreasing examples, the root enclosure and the rational inequalities for the taper. The next two certify four strict two-pole gaps and the strengthened taper constants by rational arithmetic. The sixcell and convextail scripts check five six-cell examples, the prescribed-mass limit, 24 consecutive intervals, a ten-cell lower example and the two ratio tests excluding every other negative lag for the six explicit banks. The flat, cone and blocks scripts check the 116 boundary faces, the 2,340 entry intervals, alternating growth and the new inequalities. The blocks script uses positive arcs for an independent face test and 1,394 different squared interval tests. The new tests cover 128 schedules, 1,274 rational tilts, 11 interval certificates, four corrupted records, one remote screen, 26 direct scans and a deliberately uncertain decision. The most recent checks cover parity bounds, the revised schedules, all 4,096 supports through lag 24, large integer positions, rescaling, false active sets, direct tests, local corner solves and six invalid records. The benchmark commands check 102 risk and realization entries across seven problems, 15 separate prefix excesses, the 23 printed table cells, the stated matched-accuracy example and 639 chronological outputs against independent convolution. The [experiment guide](benchmark/README.md) gives further detail and directions for regenerating all proposals. [Prefix.md](benchmark/Prefix.md) explains the finite witness calculation. LP timings describe one run and exclude verification and execution.

The [Lean guide](Lean-guide.md) distinguishes statements checked for the article from a separate addendum to the [longer preprint](https://github.com/Refacte/periodic-filtering/releases/tag/v4.0.0). The latter is independent and may be read separately. The article stands on its own. Rebuild it by running pdfLaTeX three times from the paper directory with article.tex as input. Build the supplements in the same way with clipping.tex, exhaustion.tex, price.tex, response.tex, lags.tex, locator.tex and support.tex from Notes. The supplied SHA256SUMS records the files before rebuilding. Use a working copy for tools which write logs, caches or compiled objects.

OpenAI Codex assisted with mathematical development, proof review, numerical work, Lean formalization, literature searches and drafting. Independent review of the analytical arguments and interpretation of the evidence remains important.
