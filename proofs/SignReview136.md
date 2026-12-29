# Audit of the interpolation and finite stationary sensitivity tests

[Correction](../paper/Erratum135.tex) · [Theorem 368](../paper/Ambiguity135.tex) · [Original computation](../computations/ambiguity135.py) · [Independent residual test](../computations/independent368.py) · [Stationary comparison](../paper/Noise136.tex) · [Load certificate](../computations/noise136.py)

## What survives an attempt to break Theorem 368

The two signs hold in the specified interpolation problem. The revised [§965](../paper/Ambiguity135.tex) clarifies the original wording. It is $H$ alone that starts no earlier than degree 371. The full change $\eta(H\pm D)$ begins in degree 370. The witness fixes the prefix of $C$. A physical prefix is not assumed to equal this one.

**§963, lines 4–17.** From $W_k=A^k/(b(k-1)!)$ the correct successive factor at $k=369$ is $A/369$. The direct scale at 370 is checked afresh. The corrected nominal position term is 6.7420168987912 to the shown precision and the nominal mean measurement price is 27.995246830179. The latter is only about $1.79\cdot10^{-10}$ above the quoted lower endpoint. Both intervals pass with room against the outward radii. Earlier weights were computed separately.

**§963, lines 19–40.** The coefficient variable is $x=\epsilon/\rho$, not $\epsilon$. The three inputs are exact dyadic proposals from three different truncations. The caps in the synthetic problem are prices for the stripped observations. No conversion of the 744 proposals into observations for the 489-node stationary system is justified.

**§964, lines 4–22 of Ambiguity135.tex.** The two complete circles have 215 and 245 representatives, respectively. Of the seven higher representatives 0 and 372 are real and five are paired. Thus there are twelve distinct prescribed points. For example indices 371 and 373 are conjugate. The common roots across grids need no disjointness assumption. Constraints are checked at each physical angle, including zero.

**§964, lines 24–35.** Write $V_{jh}=z_j^h$, $0\le h\le458$. The matrix is $VV^*/459$. Its first twelve columns before taking the Gram product form an invertible Vandermonde matrix. Multiplying the right side by $z_i^{-371}$ cancels the phase of $x^{371}$ at the prescribed point. Reflection conjugates the data and permutes the matrix, so uniqueness gives $v_{-j}=\bar v_j$. Each coefficient of $H$ is then real by pairing. No test of numerical overlap supplies this exact identity.

**§964, lines 35–43.** The sign convention matters. The negative-phase DFT divided by 489 recovers the coefficients from the values. Folding coefficients modulo $x^{429}-1$ followed by a negative-phase DFT evaluates at inverse roots. Conjugating reverses that sign for real coefficients. The largest older-grid discrepancy is below .019461 of its own price. The smallest price there exceeds $2.5988\cdot10^{-1425}$. At the newer nodes the minimum slack after charging $H$ exceeds 2.90090 in units of $\eta$.

**§965, lines 48–60.** The eight multiples of 93 have $x^8=1$. At the other four points $x^2$ is either $\omega_{744}^2$ or its conjugate. One vanishing factor suffices. For $|u|=1$, subtracting $(1+q)^2|1-u|^2$ from $4|1-qu|^2$ gives $2(1-q)^2(1+\Re u)$. The finite geometric remainder contributes $1+q^{37}$ per factor, including the case $u=1$. The resulting 2.84313 bound fits the new slack. The old grid uses the sum of its relative discrepancy and the common uniform motion divided by its **minimum** price.

**§965, lines 60–66.** The nonconstant coefficients of $f$ are negative and sum to $-1$ since $f(1)=0$. The absolute coefficient sum of $D$ is at most $2.30\cdot 2^3$, even where powers collide. The maximum degrees are $371+458=829$ and $370+37(8+2+2)=814$. The radius $1.67/(4096\rho)$ exceeds one. Hence multiplying each absolute coefficient sum by the corresponding largest power bounds its entire disk norm. Adding the cost for $C$ gives less than $2.216\cdot10^{-80}$.

**§965, lines 68–84.** The held coefficient is exactly $\sum_{j=0}^{62}y_j/(2(371-j))$. It is a Taylor coefficient, so the restoration incurs no held alias. The factor $\rho^{-370}$ applies to the interpolant coefficient alone. The positive gauge costs less than $2\cdot10^{-67}$. Subtracting and adding $2.30W_{370}\eta/\rho^{370}$ yields endpoints near $-5.9699611$ and $19.4539949$. The first comparison disk alone is sufficient for this pair of witnesses.

## Executable checks

* Lines 14–28 of [ambiguity135.py](../computations/ambiguity135.py) pin three ledgers and the decompressed held input. The record parsers bind representative, path content, order and the real-axis condition. The 340-bit midpoints in the held polynomial define the reference. Its 63 coefficients are exact dyadics after rescaling.
* Lines 29–49 use 6400-bit balls. The 744 proposal conversion can round and is enclosed outward. Exact reflection on the real nodes follows from the input check. Containment of zero in a computed imaginary part is a consistency test. The exact symmetry justifies projecting onto the real part.
* Lines 50–65 check the 429 transform and all higher discrepancies. The latter are divided by $10^{-1615}$, not by the 744 price. The real-axis check uses the fact that the actual values are real. The ledger subset assertion excludes a substitution of the interrupted path or a second angular sample for an existing one.
* Lines 66–76 compute $W_{370}$ directly before reducing precision. The earlier high-precision enclosures remain valid. Lines 77–98 solve the Gram system and use a geometric ratio except on the diagonal. For canonical indices equality of angular fractions detects every zero denominator. The checks using overlaps are diagnostics only.
* Lines 99–113 restore the disk and score bounds. The last gauge interval is a hull containing zero and the outward bound. The use of $n=459$ is consistent with degree $370+n$ for the first motion.

The independent test recomputes slot 370 by direct paired phases, finding agreement to better than $10^{-1800}$ before amplification. It evaluates every kernel by a 459-term polynomial, including the coincident arguments. The midpoint $t$ of the numerical solution is used solely as a candidate. Direct outward computation gives
$$
 \|I-K\|_\infty<.984,\qquad \|Kt-b\|_\infty<10^{-45}.
$$
Thus $ \|v-t\|_\infty<10^{-45}/.016$ by the Neumann series. Repricing with this larger component allowance gives $\sum |v_j|<.872$ and minimum slack above 2.900. This independently justifies the enclosure without using the linear solver's reported accuracy. The direct kernels use 680-bit working precision because repeated rectangular ball multiplication can widen even at a point of unit modulus.

## Why the stationary comparison is a different test

The next test uses the stationary equations with additive **raw row** errors. It is a lower bound on worst-case propagation around the unforced finite solution. The interpolation result concerned positions within specified disks centered on the actual proposed positions. Neither argument supplies the missing signed arithmetic information. In particular, the new branches need not lie in the measured disks about those proposals. Even the two opposite shifts need not give two opposite final signs, since the unforced value is unknown.

**Polynomial construction.** A useful way to enforce real nodal errors is to multiply an even cosine series by $x^{489}$. This phase is invisible at all 489 evaluation nodes but shifts every negative frequency into nonnegative degree. A band limit of 119 preserves the prefix through 369. The factor $(1-c_8)(c_2-\cos(4\pi/744))$ enforces all twelve zeros while consuming only ten frequencies. For discovery one can minimize the sum of absolute coefficients of a length-110 cosine series with $a_{109}=7.68$, demanding that the product at each representative fit $10^{1625}R_i-.002$ in absolute value. Rounded multiples of $10^{-6}$ are checked directly. No optimization claim or floating-point tolerance of a search solver enters the proof. The two extreme Laurent coefficients are **negative**, namely $-a_{109}/8$. The real signs assigned to each equation absorb this common minus.

**Checking the caps.** The checker separately parses the ordinary line, recomposes the complete old three-term price and requires exact equality with the validated price for every representative. The minimum ordinary slack is above .00198 before multiplying by $10^{-1625}$. Reflection supplies the omitted nodes. For 429 points the coefficient sum times $10^{-1625}$ suffices everywhere. At the twelve higher points a factor vanishes exactly, without any equality of terminal charts. The upper branch at each such point therefore coincides with its **unforced degree-2351** value by uniqueness. There is no claim it coincides with the degree-4001 observations.

**Continuation.** The actual bound $.977r/\rho$ lies between 40 and 42. The sum $4\sum|a_m|=240888.741592$ includes both factors and accounts for the two contributions of $c_m$ via their absolute sum one. On this disk the normalized cost is below $10^{-632}$ even allowing a factor two for $|\alpha|^{-2}$. At fixed position the starting branch is the degree-2351 return of §930. The §627 bound applies to the displacement by continuation, using the same interior derivative reserve, no terminal discrepancy and a normalized source at each interior pair. The very small displacement bound applies up to a hypothetical first exit, so exit is impossible. One cannot infer the stationary solution just by solving at the held position.

For the second step take the degree-2001 terminal-forced scalar map of §660. Its input is the difference from this reference at $J$, evaluated at its own output position. Relative to the unforced degree-2351 map the additional fixed-position terminal difference in the constant frame is below $2\cdot10^{-616}$. Both maps remain contractions on the $10^{-56}$ ball by the bounds in §930. In the maximum norm the half-unit position disk costs two by Cauchy. Even twice the displayed gain would suffice. Subtract the fixed-point equations and divide by one minus the gain before applying the position or stripped inverse. The error goes into the **last** analytic summand only. In particular the additional alias uses $(R^{370}(R^{489}-1))^{-1}$ with $R=.977r/\rho$. No enlarged domain for the two earlier summands is inferred.

**Constant inverse and signs.** There is no equality assumption between the degree-2001 and degree-2351 constant solutions. The terminal difference and its Cauchy derivative correction in §930 are small enough to repeat the bounds of §§706–707 within the same allowances. At mesh zero the selected solution remains within the $6\cdot10^{-69}$ lower-state bound since the earlier $5\cdot10^{-69}$ bound leaves ample space. In §641 the extra terminal derivative bound costs at most $2\cdot10^{-300}(1.4\cdot10^{10})$ before inversion. The upper state tube, hence the normalized current and delayed derivative estimates of §707, remain unchanged. The response row is transported at **fixed** position. Its dependence on the position then enters via the full lower inverse, as explained in §656. Each real source carries an independently chosen sign. A common sign for the two entries or for all sites would need another proof.

[The recursion](../computations/noise136.py) sums the response before advancing at each $2450\le j<21000$. Its outward bound exceeds $1.56261\cdot10^{10}$. At order 370 no quadratic term in the jet difference can enter because lower slots agree. The stripped output multiplier at zero is already included in that response. Multiplication by $.96\cdot10^{-1625}W_{370}/\rho^{370}$ yields above 8.29 in $G$. Applying $369\cdot368/(226\cdot227)$ converts to $X$. Gauge and held contributions cancel on subtraction.

The implied obstruction applies to an independent, symmetric allowance for each raw row at each node. A smaller rigorous error for the actual arithmetic can still come from a correlation or a one-sided restriction on those rows. A fresh sign does not follow by lowering only the Fourier alias allowance or tightening the inverse norm within this independent class. No physical trajectories were generated for these tests.

## Reproduction

Run with assertions enabled from the computations directory under the dependencies in [Solver134.md](Solver134.md).

~~~text
python -B ambiguity135.py
python -B independent368.py
python -B noise136.py
~~~
