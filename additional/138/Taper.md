# Theorem 4 · Tail and realizability audit

The line references are to the 17-page version of integer.tex before the new offset insertion. The four formal files cover only the statements traced here. The cell analysis, global minimax representation and inexact optimization bound require further ingredients.

## Lines 8–39 · Algorithm, endpoints and exact realization

The continuation of F past one is important. On the unit interval its factorization is
$$
 F(v)=v^4\left[1+4(1-v)+10(1-v)^2+20(1-v)^3\right] .
$$
The difference F(y)−F(x) for $0\le x\le y\le1$ expands with nonnegative coefficients in the three gaps $x,y-x,1-y$. The clamped polynomial is nondecreasing and bounded between zero and one. Thus all the added densities are nonnegative and zero on $x\le4k$. Each added height vanishes through $4k$ and each added hat integral vanishes strictly before $4k$. At $4k$ the right half of the hat generally contributes. This strict endpoint distinction matters in the exchange at the end of the proof.

For each component the neighboring cap terms sum to at most the middle hat mass, independently of the sign of a prefix tap. At zero the special condition $p_i(1)=0$ is also satisfied. The added taps are nonnegative, though some full taps can be negative. After translation by one period, the hat at site $5k+1$ first has its entire support in the pure exponential tail. The adjacent mass minimum therefore scales from site $5k+2$, and the resulting taps from site $5k+3$, which is no larger than $8k\le B$.

The Lean verification uses the two translated halves of a single hat in coordinates on $[0,1]$. The initial full hat contains only the right half. Both halves are allowed in the tail formula even at site zero, where the added integrands vanish identically. Thus the convention for the missing neighbor has the correct value. The full-density moment checks are exact. For one normalized pole of weight c, rate l and ratio $r=e^{-l}$ the initial mass is $c-c(1-r)/l$ and mass $n+1$ equals $c(1-r)^2r^n/l$. These yield total mass c and first moment c/l. Summation over the bank gives the right answer even with coincident rates, and the height correction leaves both moments unchanged for any admissible finite prefix. The filter-class proof permits any finite bank and arbitrary repeated poles.

## Lines 220–233 · Uniform cap and assembly loss

The old proof uses $j\ge4k+10$. Its ratio estimate is valid, including the continuation of F at the right endpoint. The lower bound through the minimum relies on both the fourth-order factor and monotonicity of the continued F. On the interval to the right of j use monotonicity explicitly. Since $e^{-2\alpha}\ge1-2\alpha\ge1/2$ when $0<\alpha\le1/4$, the bound there and the old $0.8^4$ factor suffice.

There is a sharper uniform answer. The common starting offset for exact slow caps is **three**, with an explicit failure family at offset two. This is the least integer offset uniformly over all sufficiently large k and all arbitrarily slow positive rates. It need not be the first exact site of a particular bank.

For $j\ge4k+3$, every $x$ in the left hat satisfies $x\le j$, and F attenuates no faster than the fourth power. Thus $p(x)\ge(1-(j-x)/3)^4p(j)$. To integrate the left hat, use the points $j-2+t,j-1+t$ and weights $t,1-t$ for $0\le t\le1$. Their weighted mean is exactly $j-1$. The tangent to $u^4$ at $2/3$ gives the factor $16/81>3/16$. The right hat has factor $1/2$ by the elementary exponential inequality. Both exceed twice the proposed coefficient $3/32$.

At $j=4k+2$, $k\ge100$ and $0<l\le1/100$, compare the value with the left hat after factoring out $U=a e^{-lj}/k^4$. The value is at least $528U$ since the distance polynomial is at least $33$ for $0\le v\le .02$. On the left hat the exponential ratio is at most $50/49$. The identity
$$
11/4-t^5-(1-t)(1+t)^4=3(t-2/3)^2(t+1)^2+\tfrac53(t-1/2)^2
$$
yields a hat mass at most $(35\cdot50\cdot11)/(49\cdot4) U < 99U$, strictly below $3/16$ times the value. A positive single pole is enough, and the proof permits arbitrarily small l. In fact, integrating that quartic instead would sharpen this comparison. No asymptotic limiting argument is necessary.

For the budget, shift to $j=4k+1+n$. For a slow pole the discrepancy vanishes outside $n=0,1$ and there it is bounded in absolute value by $q\,35\cdot2^4/k^4$ times $a e^{-l(n+1)}$. For a fast pole, the discrepancy equals the nonnegative capped height. Discount the translated density by $e^{-4kl}\le24/(\alpha k)^4$, using the quartic Taylor term of the positive exponential. Summation gives
$$
 \sum_{j\ge0}\left|\sum_i V_{i,j}-q\chi(j)s(j)\right|
 \le \frac3{32}(560+24/\alpha^4)\frac S{k^4}.
$$
This estimate is independent of bank cardinality and pole separation. The budget constant deteriorates with a smaller chosen cutoff, as allowed by the proof. The algorithm has no cutoff parameter. For the prefix pressure, $\Phi_a$ is nonincreasing as a function of a including the zero convention. Splitting at $|v|=|u|$ indeed gives the advertised comparison. If $|v|\le |u|$, absorb into four times the minimum for u. Otherwise use $|u+v|\le2|v|$.

## Lines 235–247 · Final splice and clipping

At $m=4k-1$, change only heights strictly before m. The last changed cell starts at $m-1$, and the last changed tap is at m. At that tap the exterior height $m+1=4k$ is exactly unchanged. Its hat support extends only to $4k$. This avoids the possible discrepancy of the hat mass at the following node. The clipped prefix substitution costs at most the true-width excess by equality of the two prefix infima and monotonicity in width. Likewise the extra true-width charge on full assembled taps never exceeds the prefix penalty increment by the established tap-wise inequality. Both uses of the prefix excess may be combined inside the theorem's universal constant. No claim of using it only once is required.

The construction works for $k=1$ at the algebraic level, while the comparison proof requires sufficiently large k. No estimate uniform in conditioning of a finite precision implementation follows merely from these identities.

## Formal statement map

All four source files use the pinned Lean 4.30.0-rc2 environment of the article. The 77 statements compile without warnings. They assume exact real algebra and the imported numerical-analysis library. In the formal notation, a is the pole amplitude $c_i\lambda_i$, l is the rate, and a finite index set s selects the poles. The formulas permit zero amplitudes. Every pole in the summability and affine results has positive rate.

| Source | Count | Verified scope |
|---|---:|---|
| Taper.lean | 48 | The septic, its ordering, translated hats, explicit sharp slow offset, geometric taps, nonnegativity, prefix zeros and summable bank residual. Real first moments of the height array are summable. |
| SharpnessTaper.lean | 5 | The uniform offset-two counterexample for $k\ge100$ and $0<l\le1/100$. The polynomial and exponential inequalities are checked as part of the proof. |
| Hat.lean | 14 | The two half-cell integral formula, exact mass and first moment of the full exponential bank and splitting the full hat integrals into recent and tail terms. The change of variable from the conventional half-line triangular integral to local coordinates is the mathematical definition bridge. |
| Realization.lean | 10 | Actual coefficient array from the full bank hat and the capped height correction. All three conditions of filter-class membership hold simultaneously by Realization.admissible. The recurrence polynomial is the product of the monic factors with roots $\exp(-l_i)^B$. |

The affine target is the exact exponential moment written in closed form. The one-cell integral is proved using the derivative of an explicit primitive. The infinite sums use geometric-series identities. The conversion of the original half-line target on general signals to the Peano representation, cell-level curvature growth and quantitative global minimax identification are separate matters. These four files alone do not establish Theorem 4's rate.

The sharper offset is a property of the slow tails in the specified construction. It does not say that a mixed filter cannot reach a close approximation by another formula or that a finite-word implementation is certified.
