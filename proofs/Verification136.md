# Checks of Theorems 377–387

[Results and assumptions](Checks136.md) · [Manuscript](../periodic-filtering.pdf) · [Computation guide](../computations/README.md) · [Formal scope](../lean/README.md)

Three questions here have different answers. How many scalar evaluations suffice under the analytic disk bounds? How sensitive is one coefficient to admissible equation errors? Which coefficients of the physical solution have actually been enclosed? The first two can be studied without computing another physical trajectory. For the third, the last positive enclosure in this range remains $X_{370}$.

## 377–378. Arbitrary interval budgets

In [§§984–987](../paper/Taut136.tex) the admissibility condition is $E_i-E_j\le S_i-S_j+B$ for $0\le j<i$, with $E_i$ the accumulated adverse energy. If $D_i=\max_{0\le j\le i}(S_j-E_j)$ then $E_i+D_i\ge S_i$ by taking $j=i$. Every earlier choice of $j$ gives the upper bound $S_i+B$. As $D_i$ is nondecreasing and $D_0=0$, no increment decreases. Raising the final value to the upper wall changes only the last increment. Conversely the two wall inequalities imply every interval inequality by subtraction. Nonnegative increments permit the adverse square roots to be realized simultaneously. This last statement concerns the abstract error class.

At a contact with slope change $v_i<v_{i+1}$ the derivative of the regularized concave objective with respect to the intermediate ordinate is positive. Hence a candidate needs an upper contact there, and a lower contact at a strict fall. For sufficiency the comparison by concavity applies to the regularized objective for every positive regularizer, including candidates with zero slopes. Taking its limit requires only a finite sum. Strict concavity in the increments gives a unique polygon even if a segment is collinear with several wall points.

For the scan, a new direct upper edge whose slope falls below the opposing first slope forces commitment of the old lower edge. The remaining old upper points lie on or above the continuation of that edge. The line from the new anchor to the new upper point has smaller slope, so it stays below every remaining old upper point. The direct edge can therefore be updated without rebuilding the discarded list. With the walls reversed the same argument uses the opposite inequalities. The lower hull of upper points has nonnegative slopes because its first slope is nonnegative. Negative intermediate slopes of the opposing list never enter a square root. The operation count concerns updating the value for each end. Listing all optimal polygons separately could require quadratic output.

See the [contact and stress tests](../computations/taut136.log) and the [formal lemmas](../lean/formal136/Taut136.lean).

## 379–380. The enlarged spatial chart

In [§988](../paper/Raw136.tex) the independent variable is $u$, with $\mu$ and the rate fixed. Evaluate the factored denominator at the actual parameters before using it as the analytic extension in $u$. Its slow factor is $1+(-1)^i e^u$. In $|u|\le2.01<\pi$ its only possible zero is the odd-row simple zero at the origin. The fast factor has no zero by $|r\mu^2|e^{2.01}<1$. On odd rows the regularizing multiplier dominates the required price at the actual mesh since

$$
 \frac{2|u|}{.999\cdot4001D}\ \ge\ \frac{i-1}{4001}\frac dD\ \ge\ \frac dD .
$$

For a sum of moduli one may choose phases attaining the sum at the point being bounded and apply the maximum principle to that linear combination. In particular no independent maxima for numerator and inverse determinant are needed. The [arc computation](../computations/raw136.py) retains both Cramer numerators through degree three. Conjugation takes the lower semicircle to the upper while conjugating the two parameter boxes into themselves.

The [low rows](../paper/Effective135.tex) cost at most $.199(124/125)=.197408$. The contribution from products of low rows to indices at least 4002 gains $(124/125)^{4002}$ relative to the low sum at $1.25$. Terms with a high factor are bounded in the triangular induction by $.001 J'(.199)<.00096$. Thus the $.001$ high allowance is consistent and the sum stays below $.199$. These bounds use the inherited chart and composition hypotheses.

For a real degree variable $l$ and $f(l)=c_0\sqrt{l/M}$, the derivative of $\log(f(l)^l)$ is $\log f(l)+1/2$. The sign is negative where $e f(l)^2<1$. This is why flooring the degree from below by 4003 can improve the bound even though $f(4003)$ need not fit the smaller tabulated $g$. Use monotonicity on the power before inserting $g$. The largest of the three [computed bounds](../computations/raw136.log) on $Cg^b$ is below $.149792$.

## 381. A stationary sensitivity example

In [§992](../paper/Noise136.tex) the highest Laurent frequency before multiplication by $x^{489}$ is $8+2+109=119$. It comes from a unique product and has coefficient $-a_{109}/8=-.96$. The opposite frequency has the same coefficient. The shifted load starts at 370 and ends at 608. It is real at the 489 nodes since $x^{489}=1$ there. The older 429-node test bounds moduli and does not require the shift to be one. The two analytic branches use opposite signs for the raw loads.

For every coefficient below 370 the additional forcing is zero. At 370 only the constant inverse acts on it, because any positive-order perturbation of the inverse would raise the degree. The [response calculation](../computations/noise136.log) then gives shifts exceeding $8.29$ in magnitude for the normalized finite coefficient. The common unforced center in this argument need not be the numerical proposal. The two forced solutions need not fit every positional constraint of an actual rerun. This establishes sensitivity to independent equation errors, leaving the physical sign undetermined.

## 382. Which seed is used?

The [fixed-site proof](../paper/Tail136.tex) retains the original site $S=P^{30000}$ and uses $N_0=P^{82000}$, where $P=2^{2^{10^8}}$. The proof requires control on a product of input balls. A seed displacement occurs once. A mesh perturbation enters the recurrence at every site. In particular

$$
 10S^{5/2}P^{10}S^{-2.51}=10P^{-290},
 \qquad
 S^{1.514}S^{-1.72}+S^{2.514}S^{-2.72}=2P^{-6180}.
$$

The second estimate fits the $P^{-6000}$ data allowance of the simultaneous solve. At a matching site the term $2PS^{1.01}c/N_0$ costs $2cP^{-51699}$ against $P^{-51600}$. The larger local mesh disk is used with translation held fixed. On exit one absorbs the full outgoing time in the base before dividing the state discrepancy by the generator. Paying the outgoing time again as a discrepancy would invalidate this comparison.

The [separate change of site](Splice136.md) takes $T=P^{11000}$ and $L=P^{36000}$. Its matching exponents become $-23899$ against $-23100$. In the logarithm contraction of Part 4, use the stronger $|\sigma|\le3$ on $|h|\le P^{-10}$ from [the sector estimates](Rim112.md). The derivative in the unknown $u$ is bounded by the product of the exponential modulus and $|\sigma/((1+h\sigma)u)|$. Here $|u|\ge3|Z|/4$ and $|hZ|\le2c$, so the claimed $10/|Z|$ bound follows. The looser bound $|\sigma|\le P$ used for a different estimate in Part 3 would not give this constant.

There are three identification steps in the stronger result. At zero mesh one compares the critical orbit and the limiting graph from the right, using terminal decay and a bounded product. On a positive real overlap the same normalized solution at infinity must reach the same regular inverses and the same stationary fold. In the left sector the time fixed by the zero mean and the continued logarithms must agree on the common domain. Continuation then identifies the sectorial solutions. Equality of formal coefficients alone would leave room for exponentially small differences. The reduced cutoff in §1002 is conditional on these identifications. The main cutoff in §1000 uses only the original site.

For either choice, if the analytic start is $N_*$ and $Y=2^{74}N_*$, then $dY=N_*/16$. The harmonic contribution to the logarithmic bound, including the diameter cost, is at most $(.015+43\cdot.64/16)N_*=1.735N_*$. This leaves room for the final subtractions. The [power checks](../computations/powers136.log) verify margins in these comparisons. The sector and branch hypotheses remain analytic inputs.

## 383–384. Forecast errors and the far tail

Fix one parity, $h\in\{370,371\}$. In [§999](../paper/Sandwich136.tex) set $q_k=(z_k-w_k)/p_k$. Since $p_k=r_kp_{k-2}$, the exact increment $q_k-q_{k-2}$ is $(\Delta_k-\widehat\Delta_k)/p_k$. By the product bound of [§982](../paper/Bank135.tex), the total possible absolute change over any horizon is less than

$$
 10^{-7}(370/359)^{12}\frac{370^2}{2\cdot369}<.00002665 .
$$

The midpoint inequality applies on intervals of length two centered at the indices of this parity. The initial lower gap is at least $.00002765$. From the upper endpoints in the [corrected readout](../computations/read135.log) the two initial gaps are below $.046464$ and $.006280$, respectively. Thus $0<q_k<.047$. Multiplication by $p_k$ gives the shrinking interval, and $p_k(k+3)\le372$ gives the weaker bound $17.484/(k+3)$. Only the lower side survives if the prediction errors are bounded on one side alone.

For the far tail, [§812](../paper/Moment129.tex) gives $y_{k-1}/k=J_k+e^{-sk}h_k$. Integration over $[0,1/k]$ gives $bJ_k\ge1/(72k^{12})$. The quantity $k^{12}e^{-s(k-2)}$ decreases once $k>12/s$, so the bound at $N$ in §1000 pays both neighboring outer contributions. Positivity of the individual integral does not by itself show that the cut has a favorable signed difference. The latter step uses §820. For the first nonconstant reserve term the ratio test of [§855](../paper/Restart130.tex) has the explicit slack

$$
 \frac{m-2}{m}-\frac{k-21}{k+3}-\frac{20}{m}
 =\frac{2(k-45)}{(k-1)(k+3)},\qquad m=k-1 .
$$

This is positive throughout the range. The first term therefore contributes more than $11540/k^2$ and the remaining nine have favorable sign. Finally $576-17.484>558$ and $11539/1.000001-1>11000$. The forecast comparison holds even with independent choices at successive steps. The separate identity in §1001 telescopes only when repeated indices use identical assigned values.

See the [finite comparison in Lean](../lean/formal136/Sandwich136.lean) and the [two extreme errors](../computations/both136.log).

## 385–386. Sampling complexity

In [§§1003–1006](../paper/Cubic136.tex), all intermediate increments are used to estimate aliasing analytically. Only the final function is sampled. For $\theta=(n+1)/M$ the degree-step exponent is bounded by $e^{-12\theta K}$. Passing from site $n$ rather than $n+1$ costs at most $e^{12/a}\le e^{.2}$ when $M=aK$. On a disk of radius $D$, set $x=(.18/M)/D$. The observed frequency contributes $x^k$, in addition to the decay for a full turn of the aliases. For $u=k/K$, maximizing $u\log(Cx/u)$ over $0<u\le1$ yields the two cases $Cx\le e$ and $Cx>e$, bounded after exponentiation by $e$ and $Cx$ respectively. For the increment sum the maximum of $\theta^p e^{-12\theta}$ occurs at $\theta=p/12$. The [transform checks](../computations/cubic136.log) use these estimates at the different radii.

For [§1007](../paper/Plan136.tex) the lower bound applies to an independent sum of disk-bounded analytic functions with real coefficients. Run a deterministic rule on zero and retain the queried points and their conjugates. If this set has size at most $K$, a monic real polynomial of degree $K$ vanishes on it after padding the root list with zeros. On radius $D$ its absolute value is at most $(D+.18/M)^K$. Scaling the polynomial into one permissible summand and taking opposite signs leaves every answer zero. Inductively the queries, stopping decision and returned estimate are identical for both inputs.

When $M\le252000$, the reference disk works because $K\le4200$ and $K(D+.18/M)<1.05$. Otherwise take $n+1=\lceil M/12\rceil>21000$. Then $K(D+.18/M)\le6.78/60$ and the allowed half-height exceeds or equals $e^{-K-.2}/2$. By the [amplitude tests](../computations/count136.log), both possible weighted top coefficients have magnitude greater than $3^{-K}$ and their signs differ. Their admissible output intervals are disjoint. This argument counts distinct nodes including conjugates. It gives no obstruction to a solver that also uses stationary identities or prescribed lower jets.

## 387. The first unverified coefficient

At $k=370$ the [retained costs](../computations/repair136.log) after replacing 165 and 166 representatives exceed $6.661$ and fall below $6.565$, respectively. Sorting by price with multiplicity is essential. Exchanging a retained higher price with a replaced lower one can only reduce the sum. Thus under this additive budget, at a nominal threshold of $6.64$, even exact new values at 165 representatives cannot guarantee positivity at the threshold. At 166 representatives and replacement cost at most $.01$ the lower bound is strictly greater than $6.64-6.565-.01-.013=.052$. This exceeds the sufficient margin $.047cp_{370}$.

The new nominal value has to be computed again. The [direct phase projection](../computations/project136.log) applied to the original data leaves an interval containing zero. A successful refinement would settle $X_{371}$ alone. Permanent onset at 230 also requires the intervening signs up to the applicable tail bound.
