# Signed moment determinants, the free leading constant and a broad subcritical extension

Independent review of [Theorem 57](../paper/Match95.tex) and [Theorem 58](../paper/Precision95.tex), with blank lines included in the numbering. The code under review is [round95.py](../computations/round95.py). These are research notes. The prior section numbers refer to the paper through edition 95. The new arguments below require independent review.

I found no blocking mathematical error in either theorem as stated. There is a small comparison-sign discrepancy in the test program. The new [independent checks](../computations/precisiontest96.py) include strict comparisons at every time step and signed determinant tests. I also derive a sharp free-feedback equivalent and leading quadratic exponents on the entire subcritical band outside an exceptional set of Hausdorff dimension zero. The latter set has not been proved empty.

## Theorem 57, line by line

* **Match95 lines 1–16.** The degree counts the recurrence active from tap one. Both families are subject to the two affine equations and finite absolute second moment in §240. The noise penalty relative to the unavoidable level is nonnegative since \(\sum|\beta_i|\ge|\sum\beta_i|=1\). Uniformity over all widths requires that actual upper trials have no extra penalty. In the lower estimate it is legitimate to drop the charge. The discount factor \(p_0=\lambda\) is absorbed in constants at a fixed positive rate. The conclusions require the representation starting at the origin. Extending a late positive expansion backwards without convergence could fail.
* **18–23.** Let \(x=\log(1/\varepsilon)\). Both logarithms have form \(-j|\log\mu|N^2+O_\lambda(N)\). Testing integers on either side of \(\sqrt{x/(j|\log\mu|)}\) at sufficiently large bounded offsets proves the assertion. For exclusion one uses the monotone majorizing and minorizing quadratic bounds from a fixed index onward. The actual successive optima need not be assumed monotone. For the finitely many lower orders the singular-minor argument below gives a strictly positive lower bound independent of width.
* **25–26.** In the product at omitted node \(z^n\) all terms after extracting \(-z^j\) are \(1-z^{n-j}>0\). Each positive exponent occurs only once, and the products \(\prod(1\pm\mu^m)\) converge with positive limits. The total omitted mass is comparable to \(c_N\) since the ratios tend to \(\theta<1\). Thus the row at zero cannot cancel, although later odd rows can. The weighted sum is bounded above by the row-zero square times \(1/(1-r)\). Applying both sides of §250 yields the prescribed scale including its \(r^N\).
* **28–43.** The quadratic form is exact on every polynomial of degree at most N by expanding the finite sum before integrating. Strict positivity follows from the \(N+1\) initial distinct nodes of positive mass. The Lagrange numerator one-norm is at most the product of \(1+|h_m|\) over the other nodes. The denominator extracts \(s^N\) and the earlier-node powers \(0+\cdots+(j-1)\), and \(N-j\) copies of j. Remaining differences contribute at worst \(\prod(1-\mu^m)^2\). Subtracting the extracted exponent from \(N(N-1)/2\) gives \((N-j)(N-j-1)/2\) exactly.
* **43–49.** By the triangle inequality followed by weighted Cauchy–Schwarz, \(\|p\|_1^2\le(\sum_{j\le N}c_j p(h_j)^2)\sum_{j\le N}\|\ell_j\|_1^2/c_j\). Every initial mass is bounded below by a fixed multiple of \(c_N\) since the mass sequence eventually decreases and each early mass is positive. The sum \(\sum_{m\ge0}\mu^{m(m-1)}\) has two initial ones and a finite tail. This is where a naive unweighted estimate would waste a multiplicity factor.
* **51–56.** For a physical monic polynomial P of degree k write the normalized annihilator \(r^{-k}P(rt)=\sum q_jt^j\). It applies from the initial polygon site by the absolutely convergent shifted sums of §246. Its null vector for the scaled trial matrix is \(q_j/s^j\) followed by zeros. The real vector works for complex roots in conjugate pairs and for repeated roots. On the true matrix the quadratic form is strictly positive. On the difference it is bounded by \(\|p\|_1^2\) times the largest weighted site error. If any unweighted error exceeds one, §252 gives a constant times \(r^{2N}\), enough since \(c_N\mu^{N(N-1)}\) is bounded. Otherwise the quadratic part at the largest weighted displacement supplies the asserted factor. The origin is fixed by the first moment, so it cannot be the only discrepancy.
* **58–69.** In the N-dimensional polynomial subspace the multiplication compression T is symmetric. Applying it successively to 1 covers the monomial basis. Thus the eigenspaces are one-dimensional and each has nonzero projection of the constant function. “At one” on line 60 means spectral weights of the vector 1, not a trial node equal to 1. The Rayleigh quotient is strictly interior because a nonzero polynomial cannot vanish at all the infinitely many other atoms. The \(2N-1\) endpoint of exactness uses one projected power of degree N paired with a polynomial already in the subspace. The monic nodal polynomial is orthogonal to every polynomial of degree below N by exactness of their products. Completing the square against the monic competitor proves its extremal norm. This uses positive weights.
* **71–77.** For the normalized indicator of atom j, Bessel gives \(c_j\sum_k |f_k(a_j)|^2\le1\). Consequently the sum of absolute eigenvalues is at most \(\sum\mu^j\) even when the smallest quadrature weight is tiny. Since \(\log(1-x)\ge-x/(1-s)\) for \(0\le x\le s<1\), the modulus estimate is uniform in N. A lower bound of the form \((1-s)^N\) alone would miss the sharp comparison.
* **79–85.** Divide the difference of squares by \(1-wt\) at \(0<|w|\le s\). The zero at \(1/w\) makes this an exact polynomial of degree at most \(2N-1\). The quadrature terms containing \(\pi_N(\tau_j)\) vanish. The displayed sign corresponds to true minus trial. The identity at zero follows by continuity. On the circle the integral costs at most \(\int \pi_N^2\,d\nu/(1-s)\). The prefactor contributes \(s^{2N}=r^N\) before squaring. The first changed cell may start at \(2N-1\), which costs only a fixed factor \(1/r\). Tangent cancellation uses physical summability and the preserved origin.
* **87–94.** The affine equations follow by finite summation and sending both boundary terms to zero geometrically. Specifically \(\sum_{i\ge1}\beta_i=P_0-P_1\) and \(\sum_{i\ge1}i\beta_i=P_0=m\). For a zero node the positive-index tap list contributed by that mode is an impulse at lag one, correctly annihilated by the zero root. The physical recurrence therefore starts at lag one with exactly the allowed degree.
* **96–108.** Exactness against the test polynomial gives integral at least A, as the atom at 1 contributes A. The part from nodes below b contributes less than \(A/2\), and the rest is bounded by its mass. Thus at least \(A/2\) of the trial weights lie in \([b,1]\). On the positive interval use \((1-r\tau)^2\ge(1-r)^2\). Negative nodes cost at most \((1+r)^2\mu^{i-1}\) times the total mass. This upper estimate works for either parity. Since \(b>\mu\), beyond a fixed index the difference is positive. Earlier taps use polygon data only through their index plus one, so eventually coincide with the true taps. The current tap is included.
* **110–111.** For odd shifts the masses of odd powers are negative. Neither the simple compression in a positive inner product nor the associated Bessel argument applies as written. The signed proof below gives a different route.


## Theorem 58, line by line

* **Precision95 lines 1–10.** Here h is an absolute grid step and K is the number of available second differences. One needs \(K+2\) original observations for K positive, and at least two for the affine output. The bounded-operation count excludes the variable-range readout and the exact formation of differences from potentially huge rounded inputs. An interpretation with a single fixed-size register bank for all input slopes would be false. The statement explicitly gives the affine interface separate range and precision.
* **12–21.** At zero observations the admissible class is centrally symmetric. At any other feasible history, dividing the difference of two compatible signal/error pairs by two gives a feasible zero-data pair by convexity and symmetry. Conditional target sets are bounded intervals because evaluation relative to an affine extrapolation has finite radius. They need not be closed. Using their endpoint suprema and infima proves midpoint optimality. Translation by a common constant shifts the target by exactly that constant since the density has unit integral. Choosing the translated midpoint halfway between two lattice values proves the lower bound for deterministic rules and worst-case bounded errors. Conversely rounding the unrestricted midpoint estimator gives the upper bound \(D/2+R+h/2\), so the output-only penalty is exactly sharp in that unrestricted model. It does not establish necessary precision of all internal states. Taking negative binary logarithms of the two scales gives lines 14–15, with integer rounding absorbed in the bounded error.
* **23–30.** Expansion of the transfer gives \(1-m+P_1\) at zero, \(m-2P_1+P_2\) at one, and the ordinary second differences beyond. Since normalized propagation starts at zero, the physical reciprocal denominator multiplied by the polygon series has degree below N. Subtraction of \(mD_0\) cancels the constant term and may create degree N, so division by x gives degree at most \(N-1\). A zero node simply reduces the actual polynomial degree.
* **32–37.** For each factor in the denominator the weighted coefficient norm and inverse norm are \(1+r\rho|\tau|\) and \((1-r\rho|\tau|)^{-1}\). The bound on the node sum gives the two exponential estimates. Both constructions reproduce the first N physical polygons. In the positive moment case \(|Y_i|\le Y_0=m^2\), whence \(|P_i|\le m r^i\). The numerator norm is bounded by \(m\|D_0\|_\rho(1+(1-r\rho)^{-1})/\rho\). M may depend on the rate and \(\rho\) but is independent of N, input magnitudes and noise width.
* **39–44.** The integral of \(f'(t+1)-f'(t)\) over a unit interval is bounded by one. Observation errors add at most \(4(D/2)=2D\), and three rounded inputs add at most \(2h\). The second differences therefore stay bounded by \(G=3+2D\). The causal truncation error of W on the missing older differences is at most \(M^2G\rho^{-K}\). Extending raw observations by zero would produce an error proportional to their unbounded affine component.
* **46–59.** Each polynomial has at most N variable coefficients. A grid spacing \(h/2^{\lceil\log_2(2N)\rceil}\) allows a full spacing of individual error with room to spare. Keep the constant of the denominator fixed. On every finite horizon the residual equation is \(D_0(\bar y-y)=(\bar U-U)g-(\bar D_0-D_0)\bar y+\epsilon\) with \(|\epsilon|\le h/2\). Apply the causal inverse through that horizon. The coefficient errors in ordinary one-norm cost \(hG+h(M^2G+E)\). Since \(Mh\le1/2\), absorption gives the displayed bound. The state is at most \(M^2G+(1+M^2)G+1\le4M^2G\). Every partial sum is bounded by absolute product summation, permitting a signed accumulator range strictly above \((M+1)(1+4M^2)G\) with the indicated fractional precision. Computing the products exactly and rounding once is essential to that specific estimate.
* **61–64.** The rounded input error in the affine term is at most \(h/2+mh\). Multiplying by the approximated slope coefficient costs at most \(h/2\). The final lattice rounding costs at most \(h/2\). Arbitrary first differences force as many extra fractional bits as needed for the multiplier. K is a startup requirement, independent of the algebraic order N. The output-bit formula assumes fixed noise width when absorbing the factor G into the bounded offset.
* **66–78.** The unscaled version of the interpolation bound on d=N nodes gives the stated exponent \((N-1)(N-2)\). A symmetric perturbation bounded entrywise by \(\delta\) costs at most \(\delta\|u\|_1^2\). For \(x=\widehat v-v\) the perturbed linear system gives \((\eta_N/2)\|x\|_1^2\le\delta(1+\|v\|_1)\|x\|_1\), including the trivial case \(x=0\). This uses supplied moments and exact arithmetic after their approximation.
* **80–82.** Reversing the monic coefficients and applying \(x\mapsto rx\) costs at most one in ordinary one-norm. The transformation to U uses the initial polygon values, and their perturbations are summable by geometric weights. For the parameter derivatives one uses \(\sum i(r')^{i-1}\) and the corresponding series in \(|z'|\), both uniformly convergent on compact subintervals of the unit disk. The h-accuracy for the coefficient m in offline construction must be kept separate from the streaming readout requirement on line 62. The stated count is a sufficient moment precision, not a bound on exact elimination intermediates.

### Stability without positive moments, including the whole subcritical regime for prescribed feedback

The online proof applies to every real trial whose physical reciprocal denominator D has constant coefficient one, for which \(\|D\|_\rho\) and \(\|D^{-1}\|_\rho\) are uniformly bounded, and whose initial polygon satisfies \(\sum_{i<N}|P_i|\rho^i=O(1)\) at some \(\rho>1\). The physical recurrence may start at B and have order \(d=N-B\). In this case \(D\sum_iP_i x^i\) still has degree below N. The numerator proof, arithmetic bounds and readout then hold verbatim with N in the operation count. No positivity or real-root assumption is needed for these implementation estimates.

In particular, for **every fixed subcritical rate**, including those outside Theorem 56, the prescribed construction in Theorem 53 satisfies these hypotheses for every split. The products give the inverse bounds using \(1<\rho<1/r\), and the initial true boxed sites have a uniform geometric bound from \(|\lambda^{-2}-X_i|\le C_\lambda\). The upper implementation error and lattice lower bound in Theorem 58 therefore hold throughout the open band. For any target bound \(L_N\to0\) attained to within a constant by such ideal filters the least output resolution in bits for fixed noise width is \(\log_2(1/L_N)+O_{\lambda,D}(1)\). The explicit coefficient expansion of this logarithm still requires the corresponding approximation theorem.

A finite a posteriori sufficient test also avoids roots. For a polynomial T with \(\|1-DT\|_\rho\le\epsilon<1\) one has \(\|1/D\|_\rho\le\|T\|_\rho/(1-\epsilon)\) by a Neumann series. These norms are directly bounded by directed arithmetic on polynomial coefficients, including interval denominators. For an already rounded filter the tested inverse also yields a time-uniform bound on local state-rounding error by convolution. This is useful when a signed design supplies no trace estimate.



### An order-uniform stable realization using only the impulse norm

There is a stronger method that avoids the coefficient norms of the denominator entirely, at the cost of a structured state realization and logarithmically many guard bits. Let \(W=U/D\) be any real causal rational transfer with \(D(0)=1,\ \deg D\le N,\ \deg U<N\), and impulse sequence w satisfying
\[
 \|w\|_{\rho,2}^2=\sum_{i\ge0}|w_i|^2\rho^{2i}\le M^2,\qquad \rho>1 .
\]
Take \(M\ge1\). Assume only that this bound and the realization parameters below are available. Signed coefficients, repeated or nonreal conjugate poles and cancellations pose no problem. For the trial of §286 one has such a bound from the bounded normalized polygon and \(1<\rho<1/r\). The construction below gives \(O(N)\) real fixed-point operations per sample, uniform internal range, and absolute error \(O_{M,\rho}(Gh)\) on inputs bounded by \(G\ge1\), with \(p+O_\rho(\log(2N))\) fractional bits for internal states and constants when \(h=2^{-p}\le1\).

Let S be the left shift \((Sf)_i=f_{i+1}\) in the indicated weighted Hilbert space. Use the invariant subspace spanned by \(w,Sw,S^2w,\ldots\). It has dimension \(n\le N\) since the coefficient recurrence for \(D W=U\) expresses \(S^N w\) as a linear combination of the preceding shifts. Dimension zero is trivial. Write A for the restricted shift, b for w and \(c^T\) for evaluation at zero in a real orthonormal basis. Then \(\|b\|_2\le M\), \(w_k=c^TA^k b\), and
\[
 \|x\|_2^2=|c^Tx|^2+\rho^2\|Ax\|_2^2.
\]
In particular \(T=[c^T\,;\,\rho A]\) is a real \((n+1)\)-by-n isometry. Orthogonally change the basis so that A is upper Hessenberg, by successively mapping the part below the diagonal in each column to a vector with only its first coordinate nonzero, transforming rows and columns together. Then T has at most two subdiagonals. Columnwise elimination by at most \(2n\) Givens rotations reduces T to the identity stacked over a zero row, up to column signs. Indeed at step j the two eliminations affect rows j through \(j+2\) at most, leaving earlier columns fixed and keeping zeros below the second subdiagonal of later columns. The final upper triangular matrix has orthonormal columns, hence is diagonal with diagonal entries \(\pm1\). Thus T is applied in \(O(n)\) operations to an input augmented by a zero coordinate.

Write \(\alpha=1/\rho\). With zero initialization use \(x_j=b g_j+A x_{j-1}\), or equivalently apply T to the current state to obtain the output and a vector v, then set \(x_{j+1}=\alpha v + b g_{j+1}\). It follows that \(\|x_j\|\le MG/(1-\alpha)\). Approximate all rotation entries, \(\alpha\), and b componentwise within \(\delta=2^{-P}\), with
\[
 P=p+\Big\lceil \log_2\frac{80N}{1-\alpha}\Big\rceil .
\]
Compute pairs of products exactly, sum before rounding each changed coordinate once to step \(\delta\), and likewise round the componentwise state update once. Inputs are on the coarser h grid. Signs, unchanged coordinates and permutations are exact. Each rotation has matrix perturbation norm at most \(2\delta\) and contributes at most \(2\delta\) in vector rounding norm. Telescoping or iterating the norm inequality gives a full transformation error
\[
 \|\widehat T(x)-Tx\|_2
 \le ((1+2\delta)^{2N}-1)(\|x\|_2+1)
 \le 8N\delta(\|x\|_2+1).
\]
The same estimate applies to every intermediate rotation. The state update, compared with the exact update on the same current state, has norm error at most
\[
 (\alpha+\delta)8N\delta(\|x\|+1)+\delta\|x\|
       +\sqrt N\delta(G+1)
 \le 20N\delta(\|x\|+G).
\]
The initialization \(x_0=b g_0\) obeys the corresponding estimate. Since \(\alpha+20N\delta\le1-3(1-\alpha)/4\), the rounded states stay within \(2(M+1)G/(1-\alpha)\). Subtracting the exact state recurrence and summing the contractive geometric series yields uniform state and output errors \(O_{M,\rho}(N\delta G)\), hence \(O_{M,\rho}(Gh)\). Partial products and sums have bounded range by the rotation and state bounds. A product accumulator with \(2P\) fractional bits and sufficient signed range depending only on \(M,\rho,G\) suffices. This is a deterministic error estimate and does not use independence of rounding errors.

The impulse norm gives \(\sum_{i\ge K}|w_i|\le M\rho^{-K}/\sqrt{1-\rho^{-2}}\). Thus rounding the original data and truncating the past add \(O_{M,\rho}(h+G\rho^{-K})\) as in §270. The same affine interface from §271 completes the implementation. This proof concerns online stability given the rotated factors. It does not claim that computing the invariant basis or its factors from inaccurate input coefficients is well conditioned.

## Arithmetic and adversarial tests

I compared the reviewed sources against the prior manifest and reran [round95.py](../computations/round95.py). The original eight cases passed. The source under review has SHA-256 `89f13ec6063fd8d5ed6e77f7da885af5b99572d4efcc6c2b3cedb851efa62533`. The second script [precisiontest96.py](../computations/precisiontest96.py) uses only the standard library and the edition 95 coefficient builder. Run it with Python 3, bytecode generation disabled, from this folder.

* **round95 lines 1–13.** The script explicitly depends on the orbit enclosures checked elsewhere. Rounding is \(\lfloor x/m+1/2\rfloor\) for a positive denominator m and integer numerator x, valid also on negative ties. I tested 13,634 cases including ties with both signs.
* **14–34.** The augmented matrix has the rational midpoint Hankel, an identity block and the negative shifted moments. Exact elimination leaves the midpoint solution and inverse. Positive pivots are verified on these particular data. If the maximum moment uncertainty is e and L is the inverse row-sum norm, the perturbation operator costs at most \(LNe\) in maximum norm. The script checks \(2LNe<1\) and bounds coefficient displacement by \(2Le(1+\|v\|_1)\) in maximum norm, sufficient for the componentwise enclosures. Rational floor and negated floor give outward endpoints.
* **36–52.** The rate endpoints give opposite signs. The radical for z is valid only at this tie. The proposal entries supply actual centered heights with the \(10^{-48}\) error from the existing orbit checks. The program alone does not prove that error and does not pin the file identity. The new replay additionally pins the SHA-256 of the supplied proposal file. For \(1\le k\le N\), the numerator coefficient at \(k-1\) uses \(i=0,\ldots,k-1\) and \(k-i<N\), exactly canceling \(mD_k\) and suppressing the unknown \(P_N\) in the truncated product. In particular the order-one numerator vanishes.
* **53–63.** The coefficient scaling exponent uses the bit length of \(2N-1\), which equals \(\lceil\log_2(2N)\rceil\). Directed absolute errors are checked for each polynomial as a whole. The exact leading denominator coefficient and the stronger empirical diagonal-dominance test are separately checked. These are valid sufficient checks for these examples.
* **65–80.** The sawtooth error is in \([-1/2,1/2]\), the quadratic coefficient is \(1/4\) and both affine components cancel exactly in integer arithmetic. Residual states start at time zero using only existing differences. The accumulator assertion checks the final value at each time. The analytical absolute-sum bound, rather than this assertion alone, controls intermediate partial sums.
* **81–97.** If \(a_k/B^{k+1}\) denotes the kth impulse coefficient, multiplying the convolution by \(B^{k+1}\) gives the integer recurrence exactly. The weighted test with \(\rho=6/5\) and the independent polynomial residual test both give valid tail upper bounds. The residual has no terms below degree K and ends at \(K+N-1\). The subtraction omits the leading term because the truncated response is zero on these degrees. There are no negative indices for the listed orders since \(N\le K\).
* **98–112.** These checks compare ten times per stream with the rounded-coefficient reference. The slope scaling is in input grid units. The condition on \(m-\bar m\) therefore gives a cost below half a grid unit for these differences. Line 107 tests an upper bound **at most** two grid units and line 108 prints **less than** two. This is a minor overstatement of the logical strength of the comparison. The new strict checks below establish the stronger inequality independently for these streams.

### Additional exact replay

I computed a different 256-term dyadic approximation to the impulse response, with each coefficient rounded down in the construction. No accuracy of those proposed coefficients is assumed. I certify \(\|\bar U-\bar D_0 W_{\rm FIR}\|_1\) directly, including all high coefficients, and divide by \(1-\sum_{i>0}|\bar D_{0,i}|\). This bounds the full convolution error, including the missing infinite tail, by less than \(10^{-4}\) grid units on each tested input. I checked every update of the original streams, the streams with signs reversed, and a bounded forcing combining alternating extremal noise with changing curvature. All 98,304 comparisons were strictly within two grid units of exact linear convolution with the rounded coefficients. The affine multiplier enclosure was checked on the original and reversed slopes and three small differences at every time. The script additionally tests 72 Cauchy determinant identities and 48 modified determinant identities for the proof below, using exact rationals and including missing powers and signed masses. These finite tests supplement the proofs.

## A sharp free-denominator equivalent

Theorem 57 can be sharpened, and the sign and smallness assumptions on the masses can be removed under a tail ratio hypothesis. This argument is also independent of the small-interpolation-norm check in §274. One still needs an actual convergent moment expansion at the site in question. In particular this is not a proof that the moment hypothesis holds for all subcritical rates.

### Statement and scope

Fix any \(0<\lambda<2h_c\), \(z=-\mu\), \(s=\sqrt r\), \(0<\mu,s<1\). Use the stationary and positivity conclusions of §§70, 107, 147, 197, 248 and 252 for the true optimal sequence. Suppose its normalized polygons from a fixed site \(J\ge0\) have an expansion
\[
 Y_{J+i}=\sum_{j\ge0} c_j a_j^i,\quad a_j=z^{n_j},\quad
 0=n_0<n_1<\cdots,\quad n_{j+1}=n_j+1\ \text{eventually},
\]
with \(c_0=A>0\), all listed \(c_j\) real and nonzero and \(c_{j+1}/c_j\to q\) with \(|q|<1\). The notation skips missing atoms and reindexes the masses. Put \(b_j=c_j a_j^{B-J}\) for \(B\ge J\) and
\[
 T_d=\sum_{j<d} n_j,\qquad D_\infty=\prod_{l\ge1}(1-z^l)>0.
\]
Then uniformly over \(B\ge J\) and observation widths as \(d\to\infty\),
\[
 \boxed{\mathcal F_{B,d}\sim U p_{B+2d}\, b_d^2\mu^{4T_d}D_\infty^4,\qquad U=a/(2\mu).}
\]
In particular for Theorem 56 one can take \(J=0,\ n_j=j,\ q=\theta\). The leading constant at \(B=0\) in Theorem 57 is \(\lambda U K^2 D_\infty^4\) multiplying \(\theta^{2d}d^{-3}d_d^2\), where \(d_d\) denotes §265's \(r^d\mu^{d(d-1)}\). For \(B>0\), including odd \(B\), the formula uses \(b_d=c_d z^{Bd}\). The unadjusted Gaussian rule attains the correct scale. The sharp upper construction uses small adjustments of its terminal interpolation data.

### Signed determinants

Let \(\mathcal L f=\sum_j b_j f(a_j)\), \(H_d=(\mathcal L t^{i+j})_{0\le i,j<d}\), \(\Delta_d=\det H_d\). Write
\[
 W(S)=\prod_{j\in S} b_j\,\prod_{i<j,\ i,j\in S}(a_j-a_i)^2,\qquad W_d=W(\{0,\ldots,d-1\}).
\]
Cauchy–Binet on a truncation followed by absolute convergence gives \(\Delta_d=\sum_{|S|=d} W(S)\). A useful normalized limit, uniform also when \(B\) varies, is
\[
 \frac{\Delta_d}{W_d}
 =\prod_{i,j\ge0}(1-q_B z^{i+j})^{-1}+o(1),\qquad q_B=q z^{B-J}.
 \tag{1}
\]
To verify this, list a subset as indices \(m_i=i+\delta_i\) for \(0\le i<d\), where the displacements are nonnegative nondecreasing integers. The reversed nonzero displacements form a partition \(\kappa\) of length \(\ell\). For any fixed \(|q|<u<1\), the mass ratios satisfy \(|b_{i+h}/b_i|\le C u^h\) uniformly. In each Vandermonde difference factor out the larger modulus and retain a factor \(1-z^k\) with \(k>0\). Among pairs with a given moved larger **index**, distinct differences occur only once. Pairs with unchanged larger index have both indices unchanged. Thus comparing all the remaining products in numerator and denominator costs at most \((\prod_{k\ge1}(1+\mu^k)/(1-\mu^k))^{2\ell}\). The powers extracted from the larger moduli cost at most \(\mu^{2\sum_{j=1}^\ell(j-1)\kappa_j}\), since \(n_{i+h}-n_i\ge h\). Consequently
\[
 |W(S)/W_d|\le C_1^\ell u^{|\kappa|}\mu^{2\sum(j-1)\kappa_j}.
\]
This is summable, even with another fixed exponential in \(\ell\). For length \(\ell\) it suffices to sum over all positive ordered lists, bounding the result by \((C_1u/(1-u))^\ell\mu^{\ell(\ell-1)}\).

For each fixed partition compare with the model having nodes \(z^j\) and masses \(q_B^j\). The weight ratios tend to those in the model in absolute difference uniformly in \(B\), since all moved indices lie in the consecutive tail. The powers extracted from the differences agree exactly there. The finitely many exceptional early indices affect only factors tending to one. This proves the comparison after summation by the displayed majorant. For zero model ratio use the polynomial continuation \(q_B^{|\kappa|}\) in normalized subset weights. In the geometric model the moment entries are \((1-q_B z^{i+j})^{-1}\). The ordinary Cauchy determinant formula gives the normalized determinant exactly \(\prod_{0\le i,j<d}(1-q_B z^{i+j})^{-1}\), also at zero by continuity. The limiting product is bounded above and away from zero uniformly since \(|q_B|\le|q|<1\). This proves (1) without a positive-measure assumption.

In particular \(H_d\) is invertible for all sufficiently large \(d\). Let \(Q_d\) be the monic polynomial of degree \(d\) orthogonal in the algebraic sense to lower powers. Put \(h_d=\mathcal L Q_d^2\), which may be negative. The Schur complement and (1) give
\[
 h_d=\Delta_{d+1}/\Delta_d\sim b_d\mu^{2T_d}D_\infty^2.
 \tag{2}
\]
Indeed the exponents in \(\prod_{i<d}(1-z^{n_d-n_i})\) eventually include every fixed positive integer, with a uniformly summable tail. Moreover \(|h_d/h_{d-1}|=O(\mu^{2n_{d-1}})\). Let \(|\cdot|_\Sigma\) denote entrywise absolute sum. We will need
\[
 |H_d^{-1}|_\Sigma\le C/|h_{d-1}|.
 \tag{3}
\]
For each subset \(S\) of \(d-1\) indices let \(v_S\) be the coefficient vector of \(\prod_{j\in S}(t-a_j)\). Cauchy–Binet on the cofactors gives \(\operatorname{adj}H_d=\sum_{|S|=d-1} W(S)v_Sv_S^T\). The signed minors of a Vandermonde matrix omitting one degree are precisely its Vandermonde determinant times the coefficients of the monic nodal polynomial, up to one common sign. Since \(\|v_S\|_1\le\prod_{j\ge0}(1+\mu^j)\), the same absolute majorant and (1) yield (3).

### Two generating functions

Write \(V_d(x)=x^dQ_d(1/x)\), \(V(x)=\prod_{j\ge0}(1-a_j x)\) and use the coefficient norm \(\|f\|_\rho=\sum_i|f_i|\rho^i\). Then for each fixed finite \(\rho\ge1\),
\[
 \|V_d-V\|_\rho=O_\rho(\mu^d).
 \tag{4}
\]
Indeed expansion of the usual bordered determinant for the monic \(Q_d\) gives
\(V_d=\Delta_d^{-1}\sum_{|S|=d}W(S)\prod_{j\in S}(1-a_j x)\).
This follows by appending the evaluation row \(1,t,\ldots,t^d\) to the moment rows for powers \(0,\ldots,d-1\). A subset of length \(\ell\) in the notation of (1) retains all indices below \(d-\ell\). Telescoping products therefore bounds its difference from \(V\) by \(C_\rho\mu^{d-\ell}\), summable by the stronger majorant above.

For any monic trial \(\widetilde Q_d\) of degree \(d\), write \(\widetilde V_d(x)=x^d\widetilde Q_d(1/x)\). The exact identity
\[
 \sum_{i\ge0}\mathcal L(t^i Q_d\widetilde Q_d)x^i
 = h_d \widetilde V_d(x)
   \frac{\det H_{d+1}[\mathcal L/(1-xt)]}{\Delta_{d+1}}
 \tag{5}
\]
holds on \(|x|<1\), where the modified moments use weights \(b_j/(1-xa_j)\). To see it, replace \(\widetilde Q_d(t)\) under \(\mathcal L(Q_d(t)\cdot/(1-xt))\) by \(\widetilde Q_d(1/x)\), using annihilation of the divided difference of degree at most \(d-1\). The bordered determinant for \(\Delta_d\mathcal L(Q_d/(1-xt))\) has final row \(\mathcal L(t^j/(1-xt))\) for \(0\le j\le d\). In the modified moment matrix subtract \(x\) times the next row from each of the first d rows, top down. Alternatively, in the bordered determinant expand \(1/(1-xt)\) through degree \(d-1\), leaving \(x^d t^d/(1-xt)\). The result is \(x^d\det H_{d+1}[\mathcal L/(1-xt)]\). This proves (5) by removal at zero.

For any \(0<\sigma<1\), the determinant quotient on the right tends in coefficient norm at \(\sigma\) to \(1/V(x)\). Indeed the subset formula now inserts \(\prod_{j\in S}(1-xa_j)^{-1}\), whose norm is uniformly bounded by \(\prod_{j\ge0}(1-\sigma\mu^j)^{-1}\). Omitting indices at or beyond \(d+1-\ell\) costs \(O_\sigma(\mu^{d+1-\ell})\) as in (4). This avoids invoking positivity to control a signed quadrature remainder.

### Why every competitive trial has the same limiting constraint

Take any family on which \((H-R)/(p_{B+2d}h_d^2)\) is bounded. This is the scale tested by the construction below. Put \(u_j=\widetilde Y_{B+j}-Y_{B+j}\). The convex estimate in §252 gives
\[
 \max_{0\le j\le2d}|u_j|=O(|h_d|),\qquad
 \sum_{j=0}^{2d}s^{2(j-2d)}u_j^2=O(h_d^2).
 \tag{6}
\]
Indeed every unweighted error there is small first, since all these site weights are at least \(p_{B+2d}\). The corresponding sampled trial Hankel matrix is invertible for large \(d\) by (3) and (6), since \(|h_d/h_{d-1}|\to0\). More explicitly its perturbation maps a vector of one-norm one to a vector of maximum norm \(O(|h_d|)\), and \(H_d^{-1}\) has maximum-to-one norm at most (3). Thus smaller-order trials cannot be competitive. The order-\(d\) normalized trial annihilator, whose coefficients solve the perturbed first \(d\) rows, satisfies
\[
 \|\widetilde Q_d-Q_d\|_1=O(|h_d/h_{d-1}|)=O(\mu^{2d}).
 \tag{7}
\]
This follows by testing the true coefficient vector against the perturbed equations and using (4) for its one-norm. These matrix conclusions also hold for arbitrary first \(2d\) data perturbed within \(O(|h_d|)\), without requiring an existing trial.

At site \(B+2d\) put \(g_i^{(d)}=s^i u_{2d+i}/h_d\) for \(i\ge-2d\) and use zero farther left. For unit delay L, multiplying the trial recurrence by \(Q_d\) gives exactly
\[
 P_+ V_d(sL)\widetilde V_d(sL)g^{(d)}
 =-\left(s^i\mathcal L(t^iQ_d\widetilde Q_d)/h_d\right)_{i\ge0}.
\]
By (4), (5), (7) and the convergence of the modified determinant quotient, the right side tends to \(-\delta_0\) in absolute sum. The filters tend to \(V(sL)^2\) in the same norm and their causal inverses also converge there, since \(V(sL)\) has summable inverse. On the left indices (6) controls the full squared norm, and any fixed right window is controlled for large \(d\) by the same argument with its smallest site weight. Pass to coordinate limits as in §279, disregarding only nonnegative cell tangent remainders before the retained windows. The limit \(g\) lies in bilateral square sum, satisfies \(P_+V(sL)^2g=-\delta_0\), and the scaled lower energy is \(U\|(1+\xi L)g\|_2^2\). This energy is at least U. Indeed \(C=V(sL)^2/(1+\xi L)\) and its inverse are causal with leading coefficient one. For \(y=(1+\xi L)g\), the unitary transform \((C^*)^{-1}Cy\) has nonnegative part exactly \(-\delta_0\) since \((C^*)^{-1}\) is anticausal with leading coefficient one. Equality is attained by \(y_*=-C^{-1}C^*\delta_0\).

### Recovery really has order d

A direct solution of the squared limiting recurrence alone could have order \(2d\). To recover a true order-\(d\) trial, put \(g_*=(1+\xi L)^{-1}y_*\), keep its entries at \(-K,\ldots,-1\) for fixed \(K<d\), and take zero farther left. Use these prescribed weighted errors in the first \(2d\) trial data, retaining all earlier sites exactly. They change the data by \(O_K(|h_d|)\), so (7) applies. Solve the **first d trial rows** for \(\widetilde Q_d\) and propagate with that polynomial. By monicity and the way it was fitted, this order-\(d\) propagation reproduces the prescribed first \(2d\) data. Its squared-polynomial row is therefore the exact displayed constraint, with the right side given by (5). The causal inverse applied to the forcing minus the known past contribution converges strongly in square sum for fixed K. Letting K tend to infinity recovers \(g_*\) by the same bounded inverse. Global upper tangent control on the late changed cells and strong convergence give the matching energy U.

For feasibility choose \(1<\rho<1/\mu\). Equation (7) after reversing costs \(O(\rho^d\mu^{2d})=O(\mu^d)\) in this norm. Thus by (4), \(\|\widetilde V_d-V\|_\rho=O(\mu^d)\). The unique zero inside this circle is real simple and equals \(1/t_*\) for \(t_*=1+O(\mu^d)\), by Rouché and the uniformly nonzero product after removing \(1-x\). The numerator of the trial generating function is \([\widetilde V_d\sum_{i\ge0}Y_{B+i}x^i]_{<d}\), since its first d data were unchanged. This is bounded in the same norm. For the constant mode, \(V/(1-x)\) has bounded norm and the degree-\((d-1)\) truncation of \((\widetilde V_d-V)/(1-x)\) costs \(O(\mu^d\rho^d)\). The remaining true modes have absolutely bounded norm since \(\rho\mu<1\). As in §277 it follows that \(\widetilde Y_{B+i}=C_*t_*^i+O(\rho^{-i})\), uniformly, and matching at \(d-1\) forces \(C_*\to A>0\). The second difference of the physical polygon gives positive taps from \(B+d\) on, with all earlier taps matched. Geometric decay and the unchanged origin restore both moments. All estimates were uniform over \(B\ge J\) and observation widths. The lower and upper arguments prove the boxed equivalent.

### What this implies for implementation

For every competitive order-\(d\) family above, including the recovered trials, (4) and (7) give the weighted stability hypotheses of the next section for all large \(d\). Indeed take \(1<\rho_0<1/r\). The physical denominator \(\widetilde V_d(rx)\) and its inverse have bounded norms at \(\rho_0\) by convergence at \(r\rho_0<1\). The normalized initial polygons are uniformly bounded by the true solution and (6), including the prefix by the global curvature bound. The same numerator argument as §270 now uses truncation below \(B+d\), giving a bounded physical numerator. For an arbitrary \(B\) this costs \(O(B+d)\) operations per new sample. For a fixed target constant above the sharp infimum one may fix K in the recovery first and then take sufficiently large \(d\), or use a diagonal sequence for an equivalent.

### Limits

The bound is fully unconditional on the neighborhood from Theorem 56 subject to the proofs of the earlier paper sections. Away from that neighborhood the moment expansion with the ratio assumption is a sufficient hypothesis. If only a sufficiently late expansion is available, this proof applies at or beyond that point. A signed tail with ratios of modulus at least one, infinitely many missing exponents, or persistent competing complex singularities is not covered by this version.
## Extension over the entire open subcritical band except a set of Hausdorff dimension zero

The following proof removes both the moment signs and any ratio hypothesis for the leading quadratic exponents. It uses only the analytic germ of Theorem 51, one parameter with the lower estimates of Theorem 56, and a block of prescribed roots separating the fitted modes from the neglected ones. The arbitrary-rate conclusions here must be distinguished from the sharp constant above.

**Claim.** Outside a subset of Hausdorff dimension zero of \(0<\lambda<2h_c\), uniformly in \(B\ge0,d\ge1,N=B+d\) and all noise widths,
\[
 \begin{aligned}
 \log(\mathcal P_{B,d}/p_N)&=[2Bd+d(d-1)]\log\mu
       +O_\lambda(N+d^{3/2}\sqrt{\log(2+d)}),\\
 \log(\mathcal F_{B,d}/p_N)&=2d(N-1)\log\mu
       +O_\lambda(N+d^{3/2}\sqrt{\log(2+d)}).
 \end{aligned}
 \tag{8}
\]
In particular the two leading quadratic exponents at zero prefix hold for almost every fixed subcritical rate. No claim of a uniform constant over this whole band is needed. For fixed rate the exceptional set in the proof can also be replaced by a deterministic hypothesis on its own coefficients.

### The quantitative nonexceptional set

On any compact real subinterval enlarged to include the tie in its interior, the functions \(\gamma_n(\lambda)\) of §240 extend holomorphically to a common complex neighborhood with \(|\gamma_n|\le e^{C n}\). Indeed in §241 the switches and the stationary coordinates depend analytically on the parameter. The current inverse on the null-sequence space persists by continuity under complex perturbations, so the analytic implicit function theorem applies to the parameter and the initial height together. Locally choose \(\sup|z|<\vartheta<\sqrt{\inf |z|}\) by shrinking the parameter disk around any real point in the open band. The convergent Koenigs argument and local inversion then give a jointly analytic germ. Overlap uniqueness, a finite cover and the coefficient Cauchy bound give the stated estimate. At the tie the nonzero coefficients and square-root estimate of Theorem 56 give \(|\gamma_n(\lambda_0)|\ge e^{-Cn}\), increasing C if needed.

Here are explicit details of the small-value argument. Cover the interval by finitely many real-centered closed disks of radius \(r_0>0\), centers separated by at most \(r_0\) along a chain starting at the tie and going each way. All concentric disks of radius \(10r_0\) lie in the bounded holomorphic neighborhood. The maximum modulus on every disk of radius \(r_0\) is at least \(e^{-C_1 n}\). At a new center the disk of radius \(2r_0\) contains the preceding disk, and the three-circles inequality at radii \(r_0,2r_0,4r_0\) propagates the lower bound with at most a change of constant at each of finitely many steps.

For each n choose a point v in each disk attaining that lower bound. Jensen's formula at radius \(6r_0\) about v bounds the number of zeros inside \(4r_0\) by \(C_2n\), counting multiplicity. Divide \(e^{-Cn}\gamma_n\) by the finite Blaschke product of its zeros in the disk of radius \(4r_0\) about v. The quotient is zero-free inside and bounded by one. Its negative log modulus is nonnegative harmonic, at most \((C+C_1)n\) at v. Harnack bounds it by \(3(C+C_1)n\) for distances at most \(2r_0\), which covers the original disk. Each removed factor there has modulus at least the distance to its zero divided by \(6r_0\), by its explicit disk formula.

For an integer \(p>2\), exclude the limsup of radius \(r_0 n^{-p}\) disks around these \(O(n)\) zeros. Its Hausdorff dimension is at most \(2/p\), by summing \(O(n^{1-p\alpha})\) for \(\alpha>2/p\). Outside this limsup, \(|\gamma_n(\lambda)|\ge e^{-C_p n\log(2+n)}\) eventually. Intersect the exceptional limsups over p. The intersection has Hausdorff dimension zero, and outside it some finite p works. Add the countably many individual zeros from Theorem 51 to simplify indexing, and take a countable exhaustion by compact bands. The late expansion at some fixed \(J=J_\lambda\) from §241 therefore reads
\[
 Y_{J+i}=\sum_{j\ge0} c_j z^{ji},\qquad
 c_0=A,\qquad e^{-C j\log(2+j)}\le |c_j|\le C\theta^j
 \quad (j\ge1)
 \tag{9}
\]
for suitable \(0<\theta<1\). The nonzero late conjugacy coordinate raised to power j costs only an exponential factor. We now prove (8) deterministically under (9).

### Separating the fitted modes from the tail

Let \(a_j=z^j\), \(T_k=k(k-1)/2\), \(P_k(t)=\prod_{j<k}(t-a_j)\), and \(P_{k,m}(t)=\prod_{k\le j<k+m}(t-a_j)\). The following estimates hold uniformly over shifts \(B\ge J\). Set \(b_j=c_j z^{(B-J)j}P_{k,m}(a_j)\). Distinct differences of node exponents and the convergent products \(\prod_{l\ge1}(1\pm\mu^l)\) give
\[
 \min_{j<k}|b_j|\gtrsim e^{-C k\log(2+k)}
       \mu^{(B-J+m)(k-1)},\qquad
 \sum_{n\ge k+m}|b_n|\lesssim
       \mu^{(B-J)(k+m)+T_{k+m}-T_k}.
\]
The intermediate m weights vanish. The tail divided by the smallest head modulus is at most
\[
 C' e^{C k\log(2+k)}\mu^{m(m+1)/2}.
 \tag{10}
\]
For \(m=\lceil C_0\sqrt{d\log(2+d)}\rceil\) and \(k=d+1\) or \(k=d-m\), choose \(C_0\) large enough that (10) tends to zero. We need only large d. The construction uses a vanishing fraction of the total order for this separation.

### Lower estimates

Take \(k=d+1\) and apply \(P_{k,m}(S)\) to the shifted true and trial data. Filtering preserves a trial recurrence of order at most d. Form the ordinary unscaled \((d+1)\)-row Hankel matrices of the filtered data and transform on both sides by the inverse Vandermonde at \(a_0,\dots,a_d\) and its transpose. The true transformed matrix is \(\operatorname{diag}(b_j)_{j<k}\) plus rank-one terms of combined norm at most \(C\sum_{n\ge k+m}|b_n|\), by the bounded sum of absolute Lagrange cardinal evaluations beyond the last node in §274. This is less than half the smallest diagonal modulus by (10). The trial matrix is singular. The inverse Vandermonde has entrywise absolute sum \(O(\mu^{-T_d})\) by §266 with node scale one, and \(P_{k,m}\) has bounded coefficient one-norm. Thus some unfiltered site among indices \(0,\ldots,2d+m\) of the suffix has error in modulus at least
\[
 c\,e^{-C' d\log(2+d)}\,\mu^{2T_d+(B-J+m)d}.
\]
Section 252 gives the square of this bound times a constant times \(p_{B+2d+m}\) as a lower bound on the free excess. For prescribed feedback apply \(P_d(S)P_{d+1,m}(S)\) directly. The term at \(j=d\) dominates the tail by (10) because \(|P_d(a_n)|\asymp\mu^{T_d}\) for every \(n\ge d\). The trial result is zero. Thus replace \(2T_d\) by \(T_d\) in the preceding bound and use weight \(p_{B+d+m}\). If \(B<J\), shift the trial to J keeping its degree unchanged. The loss in these logarithmic estimates is \(O_\lambda(d+1)\).

### Upper estimates

For the prescribed case at \(B\ge J\) the residual has absolute sum bounded by \(C\mu^{T_d+(B-J)d}\) by §251. Theorem 53 suffices. For the free case let \(k=d-m\). Solve for a monic R of degree k with \(\sum_n b_n a_n^i R(a_n)=0\) for \(0\le i<k\), using the \(b_n\) from (10). More explicitly, for the cardinal basis \(L_j\) of \(a_0,\ldots,a_{k-1}\) write \(R=P_k+\sum_{j<k}v_jL_j\). The equations are equivalent to
\[
 v_j=-b_j^{-1}\sum_{n\ge d} b_n L_j(a_n)
          \left(P_k(a_n)+\sum_{l<k}v_lL_l(a_n)\right).
\]
The sum of the absolute cardinal values is bounded uniformly by §274. Hence the right side contracts in maximum norm by (10), and \(\max|v_j|\lesssim\mu^{T_k}\). Put \(Q=P_{k,m}R\) of degree d. The residual \(e_i=Q(S)Y_{B+i}\) vanishes for \(0\le i<k\). Using the displayed equations to eliminate the first k masses gives
\[
 |e_i|\le \sum_{n\ge d}|b_n R(a_n)|
       \left|a_n^i-\sum_{j<k} L_j(a_n)a_j^i\right|
 \lesssim \mu^{(B-J)d+T_d+T_k}.
\]
Here the interpolation error costs \(\mu^{T_k}\) by summing its generating function in §276, and so does \(R(a_n)\). The remaining powers come from the tail sum before (10).

The reversed polynomial differs from \(P_d^*\) by \(O_\rho(\mu^{k-1})\) in the coefficient norm at any fixed \(1<\rho<1/\mu\). Indeed \(P_{k,m}^*\) has bounded norm, and the reversed cardinal polynomials at degree k have summed norms \(O_\rho(\mu^{-T_{k-1}})\) by §276. Since \(m=o(d)\), \(\rho^d\mu^{k-1}\to0\). Thus the entire pole and numerator argument of §277 applies, with \(\mu^{k-1}\) replacing \(\mu^{d-1}\). It uses only absolute summability of the nonconstant modes, the positive stationary mass and the unaltered early sites. In particular the trial matching the first d shifted data is admissible with positive taps for large d, uniformly over widths. Its weighted squared error costs at most \(C r^{d+k}\mu^{2(B-J)d+2T_d+2T_k}\) by inverting \(Q^*\) on \(|x|=s\), as in §276. Multiply by \(C p_B\) for the tangent bound.

For \(B<J\), continue from J at degree \(N-J\) and pad the physical annihilator with \(J-B\) zero roots for the free upper bound. Use the early-row estimate §251 directly for the prescribed upper bound. Each loses \(O_\lambda(N)\) in the logarithm. For bounded degrees Theorem 52 and (9) suffice, or include any fixed finite set of exceptional budgets by positivity of each finite-order infimum. This last positivity follows since a finite-rank trial Hankel matrix cannot match all true rows and columns by infinite support, and the rank constraint on a fixed finite nonsingular minor is closed. The powers lost by the separating block are \(O_\lambda(dm+d\log(2+d))\), proving (8).

More generally the same argument proves the leading exponents with \(o_\lambda(N^2)\) errors at any rate having a full late expansion with \(-\log |c_j|=o(j^2)\), by choosing \(m=o(d)\) such that \(m^2\) dominates \(\max_{j\le d}(-\log|c_j|)\). Every free trial in this construction has bounded physical inverse as in §§270–271 by convergence of the reversed polynomial on \(|x|\le r\rho_0<1\). This proves stability of the realization at those rates while leaving the exact required excess at an unknown rate to be certified separately.
