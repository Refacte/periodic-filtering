# Classical quadrature and spline audit for Theorems 45–46

Literature note, 23 December 2026 UTC. Comparison against the [v1.0.0 proof](https://github.com/Refacte/periodic-filtering/blob/v1.0.0/paper/Tie91.tex) and its prescribed and free scalar recurrences. The comparison calculation below is an additional derivation for a different norm. It is independent of the published proof.

## Assessment

The cleanest claim is the **sign of the optimized difference at a leading tie and its displacement on the scale of one signed endpoint error**. A decaying alternating endpoint mode already occurs in classical semicardinal quadrature. Even the fixed-origin uniqueness of the unrestricted mean approximation follows from previous work by reflection. I found no source in this search deriving the cubic price difference, the large-budget parity decision at the specific rate, or the two different limiting shifts in Theorem 46. The term “critical” can mislead here. This is a crossing of two optimized prices in a strictly contracting regime, separate from the later loss of strict contraction.

### Prior uniqueness result that applies after a simple reduction

[Damas and Marano, J. Approx. Theory 126 (2004), 60–113](https://doi.org/10.1016/j.jat.2003.12.004) prove existence and uniqueness of best convex-loss approximation of continuous integrable data by splines with infinitely many simple knots. See the [opening pages, hypotheses on the interval and knots, and Theorem 2.1](https://www.academia.edu/172339338/Uniqueness_of_best_%CF%86_approximation_from_the_set_of_splines_with_infinitely_many_simple_knots) and [Marano’s summary for the absolute loss](https://congreso.us.es/rsmeams/sesionpdf/sesion39.pdf#page=12). Use their order two, loss \(\phi(s)=s\), whole real line, and every integer as a knot.

For \(E(t)=e^{-\lambda t}/\lambda\) on \(t\ge0\), subtract \(h(t)=E(0)(1-t)_+\) and extend \(E-h\) oddly. The resulting continuous integrable function has a unique best integrable linear spline on the full lattice. Reflection followed by sign reversal preserves the approximation problem, hence this spline is odd. Restrict to the positive ray and restore \(h\). Any competing polygon taking value \(E(0)\) at zero can be transformed in the same way, doubling the error. This proves uniqueness and existence for the unrestricted fixed-origin polygon. The argument works just as well for an integrable continuous kernel of another shape.

This observation alone gives neither the decay required for admissible absolute tap moments nor the sign, noise, recursive constraints or price estimates. It does sharpen the citation needed for unrestricted uniqueness. [Pinkus (1976), Section 3](https://pinkus.net.technion.ac.il/files/2021/02/l1splines.pdf) treats one-sided approximation on a compact interval, which imposes a different restriction on the residual.

### Earlier quadrature mechanisms

* [Schoenberg and Silliman (1974), Theorem 1, Corollary 1 and §§6–7](https://www.jstor.org/stable/2005921), [accessible text, pp. 490–491](https://scispace.com/pdf/on-semicardinal-quadrature-formulae-2txxpbtbhh.pdf#page=8). Their unweighted half-line formula is characterized by exactness on integrable natural semicardinal splines. Equations (5.5)–(5.11) give endpoint corrections as sums of geometric sequences. For cubics the interior root of \(x^2+4x+1\) is \(-2+\sqrt3\). Thus an alternating correction on the half-line has clear precedent. The root and sign of a correction to a *weight* do not settle the difference of the two best *errors* after separate reoptimization.
* [Levin, Girshovich and Arro (1976), Theorems 1–3](https://www.mathnet.ru/php/getFT.phtml?jrnid=dan&option_lang=eng&paperid=39687&what=fullt) address finite-interval optimal quadrature via monosplines and Markov-type formulas. [Girshovich (1978), Theorems 2–5](https://kirj.ee/wp-content/plugins/kirj/pub/phys.math-3-1978-259-265_20230427172222.pdf) studies extremality of Euler–Maclaurin and trapezoidal rules and asymptotic optimality of Gregory corrections. The endpoint corrections serve a different comparison from allocating \(N=B+K\) with a repeating discounted tail. The [1976 fixed-node item](https://doi.org/10.3176/phys.math.1976.2.15) was identifiable from [issue excerpts](https://www.etera.ee/api/oai2/download/18990.pdf#page=103). I could not independently check its full proof.
* [Shadimetov and Usmanov (2025), formula (3) and §§3–5](https://www.mdpi.com/1999-4893/18/7/374) allow a weight, including regular weights, on \([0,1]\) and jointly treat function and derivative data. Setting the derivative count to zero still leaves a squared dual Hilbert norm. Choosing an exponential weight in that framework does not generate the sign-changing absolute Peano loss.
* [Babenko and Gunko (2015)](https://arxiv.org/abs/1505.02345) study optimal recovery of convolutions of periodic functions from linear information. Periodicity of a signal and repetition of a discounted tail of a causal rule are different assumptions. In the latter, the signal may be nonperiodic and the sampling lattice itself here has spacing one.

## A sharp control calculation for the Hilbert analogue

This calculation is mine for this audit. It illustrates what the classical alternating root can and cannot explain. I claim no priority for this auxiliary result. Use the same target \(\int_0^\infty\lambda e^{-\lambda t} f(t)\,dt\), integer samples starting at zero, affine exactness and prescribed recurrence \(\beta_{j+K}=r^K\beta_j\) for \(j>B\) with \(r=e^{-\lambda}\), \(B=N-K\). Set the noise to zero and replace the pointwise curvature bound by \(\|f''\|_2\le1\). Minimize the squared worst error. For every \(N\ge2\) the result is as follows.

* If \(r>1/2\) the unique winning stride is one.
* At \(r=1/2\) strides one and two tie exactly for every such budget. Every other stride loses.
* If \(0<r<1/2\) the unique winning stride is two, except at \(r=2-\sqrt3\) where every even stride is exact relative to the unrestricted optimum and every odd stride loses.

**Derivation.** Let \(v(t)=\sum_j\beta_j(j-t)_+\), with nodal values \(v_j\). Affine exactness fixes \(v_0=1/\lambda\) and fixes the origin tap from the remaining taps. For the exponentially decaying sequences below, the other taps are second differences. Summing the geometric tail or taking second differences proves equivalence to \(v_{j+K}=r^K v_j\) for \(j\ge B\). The squared error is \(\|E-v\|_2^2\) by the Peano representation and equality in Cauchy–Schwarz.

Write \(a=2-\sqrt3\). Orthogonality at every hat \(j\ge1\) gives
\[
 v^*_{j-1}+4v^*_j+v^*_{j+1}
 = 12r^j(\cosh\lambda-1)/\lambda^3 .
\]
Consequently
\[
 v^*_j=d r^j+c(-a)^j,\quad
 d=\frac{6(\cosh\lambda-1)}{\lambda^3(\cosh\lambda+2)},\qquad c=1/\lambda-d>0.
\]
Indeed \(\lambda^2(\cosh\lambda+2)-6(\cosh\lambda-1)\) vanishes through order two and has strictly positive even coefficients from order four. The sequence is admissible. For any competitor \(w=v-v^*\) vanishes at zero. Integrating on each interval, using \(1+a^2=4a\), and using orthogonality gives
\[
 6a\big(\|E-v\|_2^2-\|E-v^*\|_2^2\big)
 =6a\|w\|_2^2=\sum_{j\ge0}(w_{j+1}+a w_j)^2.
\]

Put \(x_i=v_{B+i}-d r^{B+i}\). The tail satisfies \(x_{i+K}=r^K x_i\). The prefix minimum is \(C_B(x_0-c(-a)^B)^2\) with \(C_B^{-1}=(1-a^{2B})/(1-a^2)\), by expressing \(w_B\) as the weighted sum of the first \(B\) residuals and minimizing their squared norm. For \(B=0\) impose \(x_0=c\) directly. On the tail the alternating mode cancels in each residual, leaving \(u_i=x_{i+1}+a x_i\). One period has constraint
\[
 \sum_{i=0}^{K-1}(-a)^{K-1-i}u_i=(r^K-(-a)^K)x_0.
\]
All such residual lists are attainable by forward substitution. The squared tail minimum is \(Q_K x_0^2\), with
\[
 Q_K=\frac{(1-a^2)(r^K-(-a)^K)^2}{(1-r^{2K})(1-a^{2K})}.
\]
Here one uses Cauchy–Schwarz with equality and repeats the block. At \(Q_K=0\) the optimum is unrestricted. Otherwise let \(M_{N,K}\) be the minimum of the displayed residual sum divided by \(c^2 a^{2N}\). Minimizing in \(x_0\) gives exactly
\[
 M_{N,K}^{-1}
 =a^{2K}(C_B^{-1}+Q_K^{-1})
 =\frac{1}{1-a^2}\left\{
 \left(\frac{1-(-ar)^K}{(r/a)^K-(-1)^K}\right)^2-a^{2N}\right\}.
\]
The finite-prefix correction is common to every stride. Hence one minimizes
\(\left|(r/a)^K-(-1)^K\right|/(1-(-ar)^K)\).
For \(r>a\) odd strides increase strictly, as do even strides by comparing averages of the two geometric sums. The stride-two to stride-one ratio is \((r/a-1)/(1-ar)\), equal to one exactly at \(r=1/2\). For \(r<a\) the odd values exceed one and the even values are below one and strictly increasing. For the latter claim, the ratios of partial sums of powers of \(r/a\) to those of \(ar\) increase since the termwise ratios strictly increase. At \(r=a\) use \(Q_K=0\) for even \(K\).

In particular, an exact finite-budget tie survives the entire Hilbert projection with a prescribed pole. The cubic tie breaking in the absolute-loss paper requires information beyond that quadratic calculation. This example provides no conclusion about a free multiplier in the Hilbert case.

**Numerical cross-check.** I independently formed a least-squares problem in the first N ordinates after subtracting the particular solution and dividing by c. Set the first ordinate to one, impose the final recurrence, and multiply the last K rows of the residual operator by \((1-r^{2K})^{-1/2}\). At 60 decimal digits, QR agreed with the formula on every stride for \(2\le N\le8\) and \(r=0.01,a,0.31,0.5,0.72,0.999\), for 210 cases. The maximum relative discrepancy for nonzero squared residuals was below \(7\times10^{-59}\) in the [packaged independent implementation](../computations/hilbert92.py) using direct residual evaluation after the solve. The same bound held for absolute discrepancies at predicted zeros. This checks the algebra numerically and does not constitute a rigorous interval bound.

## Search boundary

The search covered English and Russian terminology for Laplace and weighted quadrature on the half-line, Sard and semicardinal formulas, prescribed sites, optimal recovery from linear information, monosplines, mean approximation with infinitely many knots, Euler–Maclaurin and Gregory end corrections, and weighted Sobolev quadrature. I checked primary statements and accessible formulas above. The search does not exclude an equivalent argument in a non-indexed article, dissertation, or a different control-theory vocabulary. I would state the exact model and comparison and avoid a blanket first-discovery claim. The two shifts are limiting, convention-dependent displacements. Their existence alone does not imply a unique exact crossing for each finite \(N\).
