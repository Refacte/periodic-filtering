# The logarithmic correction and the grid limit

Review for edition 100. I audited [Drift99.tex](../paper/Drift99.tex), [drift99.py](../computations/drift99.py), the grid normalization in [Transition99.tex](../paper/Transition99.tex) and its discrete proof from lines 155–198. Line counts include blanks. My inputs are the earlier switch equations and Theorem 74, together with the existence and boundary expansions of the continuum solution in §§353–359. The continuum interval certificate deserves its own audit. In this review I found no blocking gap in Theorem 83 or the grid argument in Theorem 84. Parts I and II identify the issues that could have invalidated them. Part III gives a stronger grid estimate. Its constants are qualitative.

## I. Theorem 83

* **Drift99, lines 3–18.** The two displayed ratios use the parity-renormalized coefficients in §322 with \(t_1=1\). The scalar \(K_*\) is distinct from the series \(K\). For \(m=1\) one gets \(T_1^o=1,\ T_1^e=0\). The odd tree has just its root and the even pair has no internal nodes. For growing \(m\), both means equal \((3/2)m\log m+O(m)\). Consequently the common leading log error is \(\rho\epsilon m\log m+O(\epsilon m)\) on the stated block. A bounded limiting product implies \(\epsilon m\to0\), whereas a divergent product dominates the bounded remainder. Neither conclusion extrapolates the formulas outside that block.
* **20–26.** The functions \(F_{j\ell}\) include the extra \(c\) in the mixed quadratic term. The value at the even endpoint satisfies \(c_+=0\), so \(G_+=\eta_+\). The only three-weight mixed inputs are one odd and one even factor, including the possibility of an even width, or three odd factors. Hence the two identities with \(Q_d\) agree with §324. The implicit function for the rate follows from \(G(\alpha,-\sqrt{1-\epsilon})=0\) and the nonzero partial derivative with respect to \(\alpha\) at fixed \(x\). The factor \(1/2\) comes from the derivative of the negative root. The scalar boxes of §323 and the local implicit function give bounded derivatives. It is sufficient to expand for sufficiently small \(\epsilon\). The residual range with \(\epsilon\) bounded below has bounded \(m\), and the uniform positive estimates in §§322–325 give finite enlarged constants.
* **29–34.** The first-extra-pair identity is exact after replacing the multiplier at \(2i+1\) by its ratio in §325, which is \(i/W+O(\epsilon i^2)\) for \(i>0\) and zero for \(i=0\). All indices on the right are earlier than the output. Symmetry applies to the exact positive weights, so there is no need to replace the split law by the unperturbed tree measure. The \(p\) labels sum to \(m-1\) in both cases, including \(p=3\). With \(8m\epsilon\) retained in the absolute majorant of §323, two or more extra pairs cost \(O((m\epsilon)^2)\). A shift \(O(m\epsilon)\) in the one-extra-pair coefficient ratios has that same total cost. The convergent factorial bound permits the infinite weight sum.
* **36–45.** For the odd width, \(c_{x,-}=-A_*^2\) and the leading product is \(A_*\kappa[P^3]\). Multiplication by \(c\) supplies a second \(A_*\). The even width uses \(c_{x,+}=-1/4\), \(c_+=0\), giving \((\kappa+A_*)m/4\). The indexing in \(\mathcal A\) includes \(m=0\). For the even center the two odd labels have mean \((m-1)/2\). The weight-four term receives exactly one factor \((m-1)/(2W)\) by the preceding step. The input shifts are affine, so taking the weighted mean before substituting is legitimate to first order. One must never divide by the limiting even width, which vanishes.
* **46–59.** A pair of odd labels \(i,j\) represents even size \(i+j+1\). Thus its mean is \(2(m-1)/3+1=(2m+1)/3\), explaining the shift in \(e\). The odd divisor is the integral of \(G_x\) between \(z\) and \(z^{2m+1}\). Their midpoint is \(-1+(m+1)\epsilon/2+O(m^2\epsilon^2)\). Their difference divided by \(m\epsilon\) equals \(\sqrt{1-\epsilon}\sum_{j=0}^{m-1}(1-\epsilon)^j/m=1-m\epsilon/2+O(m^2\epsilon^2)\). The midpoint rule remainder for the average has order \((m\epsilon)^2\), including \(m=1\). The gain has positive uniform lower bound, so passing to its logarithm preserves this remainder. The two values \(m=0,1\) used by the scalar program recover the intercept and slope of an affine formula. The program does not impose a fictitious recursion at size zero.
* **61–70.** Each split has three children, including zero children, and \(m\) is exactly the number of internal vertices. The split probability of a given child size \(i\) is \(C_i/(2mC_m)\) for \(0\le i<m\), since \([x^{m-1}](1-x)^{-3/2}=2m C_m\). Multiplication by \(mC_m\) gives the displayed first-moment recurrence. Differentiation of the claimed generating series gives the stated ODE with zero constant. The derivative in the exponent of \((1-x)^{-3/2}\) gives \(2H_{2m+1}-H_m-2\) as required. For the even pair the generating series is \(2FC\), taken at degree \(m-1\), and the total probability is one.
* **72–73.** The apparent \(m\log m\) terms cancel in \(Y\), leaving a bounded entropy term and \(O(\log m/m+1)\). If \(Z<u\), the largest child fraction must exceed \(1-u\), because the sum of squares of the fractions is at most their maximum. There are at most \(um\) eligible marginal indices, each of probability \(O(1/m)\) for \(u<1/2\). This works even when \(um<1\). The bound on \(\mathbb E S\) then follows by induction, since \(m^2+(1-c)m^2/c=m^2/c\).
* **76–88.** Conditioning on the children brings down \(R x^2\) from the root and the induction cost \(Lx^2(1-Z)\) from the children. The test uses the centered \(Y\) and both signs. The loss from the negative term in the exponent is bounded below by \(e^{-|\gamma|Hx_0}\mathbb E Z(1-e^{-Lx^2})\), by the chord inequality in \(Z\). On the smaller interval the chord inequality in \(x^2\) bounds this loss below by \((C''+R)x^2\). On the rest, take \(u\) first and increase \(L\) to make the right side no larger than \(e^{-Rx_0^2}\). The same \(L\) works on both intervals. This supplies an exponential moment bound, which does not follow from a variance estimate alone.
* **90–93.** For the odd tree the log error from the local remainders is bounded pointwise by \(R\epsilon^2 S\). Jensen gives the needed lower bound after averaging. For the even pair the log correction from the centered outer split is bounded by Taylor and Jensen, while the two child errors add to \(O((m\epsilon)^2)\) uniformly. The local even multiplier has positive lower bound. The centering constant \(b=\gamma_0-\gamma/2\) is checked explicitly in Part III.
* **Program.** The bisection in [drift99.py](../computations/drift99.py) encloses the nonzero root of \(\tanh(2\alpha)-\alpha\), unique by strict concavity on the positive axis. The list in the function named data holds the Taylor coefficients \(S^{(j)}/j!\). Indeed \(S_j=(C_{j-1}/j-S_{j-1})/\alpha\) for \(j\ge1\) follows by differentiating \(\alpha S(\alpha)=\sinh\alpha\). The second factorial in \(F_{j\ell}\) is then the explicit \(\ell!\). The code differentiates before setting the formal parameter to zero. The zero enclosure for \(G_-\) is a consistency test. Exact vanishing follows from the stationary equation and continuity. The separate 186 unscaled comparisons check both parity expansions on \(m=1,\ldots,31\) at three rates. They give no uniform error constant on the infinite family.

## II. Theorem 84, the passage from grids

* **Transition99, lines 3–22.** The powers in the argument scaling and both exponential multipliers are multiplicative in the integer degree. Only the factor \(\epsilon^{-1}\) survives in a scaled product, giving the weight \(\epsilon\) for each nonconstant convolution. Each parity grid has mesh \(\epsilon\), even though the combined grid has mesh \(\epsilon/2\). This rules out a spurious factor two in the continuum integral. The delayed argument acts by \((-1)^i(1-\epsilon)^{s/\epsilon}\), uniformly tending to \((-1)^i e^{-s}\) on bounded intervals, including zero.
* **26–54.** The first row gives \(a=c(t+at)\) in nonconstant degree and the second gives the chord equation after dividing by \(1-rx\). In particular the shift multiplies the whole output, including all nonlinear terms. The determinant at the critical rate is nonsingular on any compact annulus. In the boundary data \(E_p\) behaves like \(s^{p-1}/\Gamma(p)\) times \(1+O(s|\log s|)\). When matching to accuracy \(O(s^2)\) in the normalized profiles it is necessary to retain the full \(s^{\rho s}\) factor, since its second-order expansion contains \(s^2\log^2s\).
* **155–160.** Using the odd degree \(2m+1\) rather than replacing it immediately by \(2m\) gives \(s=\epsilon(m+1/2)\). In the odd log one obtains the exact first two terms \(\rho s(2H_{2m+1}-H_m-2+\log\epsilon)-b\epsilon/2\). In the even log they are \(\rho s(H_m-1+\log\epsilon)-b\epsilon+\epsilon\mathcal K(m)/\kappa\). The remainders are \(O(s^2)\). The half-step shift and the fixed intercept disappear after taking the upper limit first at fixed \(s>0\). The extra width and center terms agree with §353 since \(E_{3/2}/E_{1/2}=3s/(3/2+\rho s)\) and \(E_2/E_1=2s/(2+\rho s)\). The same formulas bound the entries uniformly to the first mesh point using \(C_m\asymp(m+1)^{-1/2}\). In contrast, the ratio \((l C_m/\sqrt\epsilon)/(l/\sqrt{\pi s})\) at \(m=0\) is always \(\sqrt{\pi/2}\), so uniform relative Stirling approximation down to the first mesh point would be wrong.
* **163–177.** The upper envelope is measurable on the open positive axis. A diagonal choice of almost maximizing sequences proves upper semicontinuity there. On an interior truncated convolution, embed each mesh value in a half-open interval of length \(\epsilon\) beginning at its node. For any converging output sequence, both arguments in the product then converge to the two integration arguments. Reverse Fatou applies because the functions are uniformly bounded on the truncated interior. At either end of a convolution the singular side costs at most \(C_s(\sqrt h+\sqrt\epsilon)\) by summing the reciprocal square roots. The opposite side stays bounded. For multiple products one may iterate the two-factor estimate. Pairing any two singular slots costs at most an absolute constant, convolving a bounded slot costs at most \(2s\), and an unpaired singular slot costs at most \(C\sqrt s\) when another slot remains. All lengths are dominated by the exponential coefficients, also after choosing one error slot. These facts prove the assertion for infinite analytic sums without interchanging an uncontrolled family of limits. First apply the rule to the four separate errors, bounded from §359, to get finiteness of the signed error norm. Only then use that norm to bound the center errors via the signed decomposition.
* **181–189.** In the odd width equation the signed leading error is multiplied by \(c-A_*=O(s)\), and the other terms have weight at least three. In the even width equation \(c=O(s)\). In the even-center equation replacing \(A\) by \(A_*P\) in the leading weight produces the exact coefficient \(Q_{2,+}/G_+=\kappa\) at \(s=0\). All differences involving \(A-A_*P\) cost \(O(\delta)\) in the normalized error, and weights at least four cost the same. The odd equation then has leading term \(D_-W P*P*P\) with the signed remainders already controlled. A weight-five term costs \(s^{3/2}\) before dividing by the odd divisor and \(s^{1/2}\) afterwards, gaining \(s\) relative to the leading size. The endpoint beta integral is \(\pi_1*\pi_1=l^2\) and therefore the leading gain is \(3Wl^2/(p+1/2)=3/(2p+1)\). At \(p=1\) this is exactly one, reflecting the free exponential tilt. The choice \(p=3/2\) is allowed by the boundary error and gives a strict margin. Parameter differences vanish at fixed \(s\) before the limit \(\delta\downarrow0\), including the singular division. This order is essential.
* **193–195.** On \((a,2a]\) two arguments strictly larger than \(a\) cannot occur. An equality at \(2a\) with both equal to \(a\) belongs to the known part. The unknown contribution is linear and has a kernel bounded by \(C_a(1+y^{-1/2})\) at distance \(y\). The same estimate on the discrete history follows from the product bounds. Inserting the continuum solution on a new strip is justified by truncating the factorial tail then the endpoint integrals. On multidimensional integration domains the split surfaces have measure zero. Equivalently, iterate the one-variable convolutions and the finite split points used in the manuscript. The strip multiplier is uniformly below one for small enough width and mesh. Starting with a slightly larger known interval than a chosen compact subinterval avoids any ambiguity at its upper endpoint.
* **197–198.** For \(s\downarrow0\) with the degree also varying, §349 gives uniform leading width and even-center ratios, with \(m=0\) covered by the first jet. For \(J\) the odd leading weight is one, the even leading weight is two. The first odd discarded pair uses \([P^3]/P=O(m)\) at the current degree, available from the already proved §324. Later pairs may then use §323. The even first pair is \([P^4]/[P^2]=O(m)\). These estimates apply to the entire Jacobian expansion by the factorial majorant. The leading coefficients are positive by §359. For the width use the positive hat relation and induction. For the height use the chord factor with \(1-rz^n>0\). Positivity of the continuum on compact subintervals and this separate near-zero argument jointly cover the full asserted range.

## III. Quantitative grid convergence

Here is a stronger working result under the same hypotheses, using only the drift estimate and the existence of the continuous profiles with the boundary conditions in §353. Constants may depend on a fixed upper scale \(S\). No sign hypothesis beyond startup is used.

**Claim.** For any fixed \(0<c<S<\infty\), on both parity grids,
\[
 \sup_{c\le s_n\le S}|\widehat f_n-f_i(s_n)|
 \le C_{c,S}\epsilon\log(e/\epsilon),\qquad f=a,t,J .
\]
This estimate does not specify an effective constant or extend to increasing \(S\). A more precise estimate after normalizing by the discrete endpoint weights will hold down to the very first grid points. The proof uses a first-order mesh correction. Simply discarding that correction before estimating the recurrence loses the rate.

### 1. The right normalization for discrete convolutions

Write
\[
 h=n/2=m+q_i,\quad q_i=1-i/2,\quad i=n\bmod2,\quad
 s=\epsilon h,\quad m\ge0 .
\]
Thus \(m\) agrees with §348 in odd degree, and equals its even index minus one. Use \(L(y)=\exp(\rho y\log y)\), with \(L(0)=1\). For either component divide the grid and continuum values respectively by
\[
 b^\epsilon_{i,m} L(s)
 =l^{2q_i}\epsilon^{q_i-1}\frac{(q_i)_m}{m!}L(s),
 \qquad
 b_i(s)L(s)=\frac{l^{2q_i}s^{q_i-1}}{\Gamma(q_i)}L(s).
\]
Here the rising factorial is \((q)_m=\Gamma(q+m)/\Gamma(q)\). Name the normalized odd center and width \(P,A\) and even center and width \(K,B\). Use \(V\) for this four-vector, with superscript \(\epsilon\) on the grid. The output of a product is always normalized in its own parity. In particular, the prefactor of two odd unit functions is exactly one in even degree. With the tilt included their product lies between \(2^{-\rho s}\) and one on either side for real positive \(s\). At degree two its grid value is \(2^{-\rho\epsilon}\).

For a product of \(k\) nonconstant slots of specified parities, put \(q_j\) equal to the weight \(1/2\) or \(1\) of slot \(j\), \(Q=\sum q_j=q_i+d\) and \(d\) a nonnegative integer. The entire normalized product at \(s\) is
\[
 {\cal P}_\epsilon(V_1,\ldots,V_k)(s)=
 l^{2d}\frac{\Gamma(q_i)}{\Gamma(Q)}
 \prod_{j=0}^{d-1}(s-\epsilon(q_i+j))\,
 \mathbb E \left[
 e^{\rho s\sum Y_j\log Y_j}\prod_{j=1}^k V_j(sY_j)
 \right].                                                     \tag{1}
\]
If \(m<d\), the product is zero. Otherwise first draw \(U\) on the simplex with Dirichlet density proportional to \(\prod U_j^{q_j-1}\). Given \(U\), draw \(N\) multinomial of size \(m-d\) with probabilities \(U\). Set \(Y_j=(N_j+q_j)/h\). In the continuum version replace the finite product of linear factors by \(s^d\) and \(Y\) by \(U\). A single slot is interpreted by \(U_1=1\).

To prove (1), in the unnormalized sum the nonnegative indices \(m_j\) add up to \(m-d\). The sum of their weights \(\prod(q_j)_{m_j}/m_j!\) is \((Q)_{m-d}/(m-d)!\) by the binomial series. Upon division by the output weight the ratio is \(\Gamma(q_i)m!/(\Gamma(Q)(m-d)!)\). The remaining powers give \(l^{2d}\epsilon^d\), and the tilt ratio gives the entropy exponential. Integrating the multinomial probabilities against the simplex density gives exactly the normalized weights by the beta integral. The continuum follows directly by rescaling its simplex. Formula (1) is associative in the underlying products since it was derived before grouping.

### 2. Analyticity after removing the tilt

The normalized limiting vector \(V\) is analytic at the origin and real analytic on every finite positive interval. The same holds for the normalized \(J\). Here are details to ensure the regularity used in the quadrature estimate below.

Near zero use the eliminated center equation of §322, with the actual limiting coefficients \(F_{j\ell}\) and \(G\). The odd divisor \(G_-(s)=G(\alpha_c,-e^{-s})\) is \(s\) times a nonvanishing analytic function. Every odd nonlinear product has \(d\ge1\). The even divisor is nonzero at zero. Thus (1) gives a map on functions analytic in a disk at zero. Its kernels use the ordinary real \(\log U_j\), while \(s\) is allowed to be complex. The entropy factor has modulus at most \(k^{\rho |s|}\), and factorial tails dominate this and all fixed exponential growth in the number of slots. The limiting values in the order \(P,A,K,B\) are \(1,A_*,\kappa,0\). The boundary formulas of §353 divide into ordinary analytic first jets with \(O(s^2)\) errors because the whole \(L(s)\) has been removed.

Use the signed coordinates \((P,C,B,R)\) with
\[
 C=A-A_*P,\qquad R=K-\kappa{\cal P}(P,P).
\]
Given these four inputs reconstruct \(A,K\), compute the odd and even center outputs \(P',K'\) by the eliminated equations, and assign
\[
 C'=(c_--A_*)P'+c_-{\cal P}(a,t)_1,\qquad
 B'=c_+\big(K'+{\cal P}(a,t)_0\big),\qquad
 R'=K'-\kappa{\cal P}(P,P).
\]
In this display \({\cal P}(a,t)_i\) sums all input parity choices with output \(i\) and \(c_\pm=c(\alpha_c,\pm e^{-s})\). The subtraction in \(R'\) uses the input \(P\). At fixed points it gives exactly the desired signed coordinate.

Hold the first jets fixed and use the sup norm on differences divided by \(|s|^2\) and the respective component weights \(1,\eta^2,\eta^2,\eta\), where \(\eta>0\) is a small fixed number. The Lipschitz contribution in \(P'\) from its leading pure \(P\) term is
\[
 (1+O(\delta))\,3\mathbb E U_1^2=(1+O(\delta))\,3/5
\]
on a disk of radius \(\delta\) since the cubic's coefficient is \(2W l^2=1\) after division and its law has three parameters \(1/2\). All other changes in \(P'\) have cost \(O(\eta)+O_\eta(\delta)\). Indeed the remaining weight-three terms contain a signed coordinate vanishing at zero, and changes in that coordinate cost at most its assigned weight. Terms of higher weight contain an additional \(s\). In the \(C',B'\) rows all terms gain \(s\) from \(c_--A_*\), \(c_+\) or an odd product. In \(R'\) the pure leading quadratic cancels, and a change in \(C\) costs \(O(\eta^2/\eta)\). Every other term gains an \(s\) or contains a signed factor of order \(s\). These estimates follow by telescoping the products in (1). No positivity on the complex disk is required.

For precision on the choice of ball, let \(H\) be the linear jet in these coordinates. The real solution differs from it by \(O(s^2)\). Hence the analytic image of \(H\) also differs from \(H\) by \(O(s^2)\), first on the real axis by (1), then on a small disk by matching those two Taylor coefficients. The order-two weighted displacement of \(H\) is therefore bounded uniformly on shrinking disks. Choose \(\eta\) for the leading bounds, then a fixed radius in the weighted norm large enough to contain the real remainder and ten times this displacement, then \(\delta\) sufficiently small for contraction by less than \(9/10\) on that ball. The fixed point is holomorphic and agrees with the real solution by the same uniqueness estimate on the real segment. The argument only uses \(s\) and functions at \(sU_j\), so the estimates apply throughout the disk.

On a compact interval off zero, use the two original rows of §353 and the strip construction of §362. Replace the real variable by \(zs\) for a complex parameter \(z\) close to one, keeping the real fractions \(U_j\) in (1). The matrix inverses are uniformly bounded for \(s\) in a fixed compact annulus and \(z\) sufficiently close to one. Start the strip induction inside the analytic disk. At most one slot is in a new strip. The coefficients in the linear iteration are analytic in \(z\) and the operator norm is \(O(\sqrt{\text{strip width}})\) uniformly for \(z\) close to one. Indeed a new slot occupies \(U_j\ge 1-\text{width}/s\), and the remaining simplex density has exponent \(Q-q_j-1\ge-1/2\). The beta constants and entropy bounds are absorbed by the factorial series. Finitely many strips suffice, shrinking the parameter disk if necessary. Uniform iteration gives analytic dependence on \(z\). For positive real \(z\) sufficiently close to one the result is the dilation of the real solution by uniqueness. This proves analyticity near each positive \(s\), and in particular bounded first and second derivatives of the normalized profiles on \([0,S]\).

### 3. A quadrature bound uniform in degree

For the limiting normalized profiles inserted into (1), the expectation differs from its continuum counterpart by at most \(C^k/h\) whenever \(m\ge d\). The estimate holds on a small complex disk in \(s\) and on every fixed real bounded interval. It also holds if one uses grid samples adjusted by uniformly bounded multiples of \(\epsilon=s/h\). Here and below \(C\) may increase from one bound to the next.

Write \(\Phi(y)=e^{\rho s\sum y_j\log y_j}\prod V_j(sy_j)\). On the interior of the simplex,
\[
 |\partial_j\Phi|\le C^k(1+|\log y_j|),\qquad
 |\partial_{ij}\Phi|\le C^k/\sqrt{y_i y_j}.
\]
These estimates follow by differentiating the entropy and the analytic inputs, including the case \(i=j\). Conditional on \(U\), put \(z_j=\mathbb E(Y_j\mid U)=((m-d)U_j+q_j)/h\). The conditional variance is at most \(z_j/h\). In the integral Taylor remainder from \(z\) to \(Y\), each coordinate is at least \((1-t)z_j\), canceling the Taylor weight \(1-t\) against the Hessian bound. The linear part averages to zero. Cauchy–Schwarz then bounds the conditional error by \(C^k k^2/h\). From \(U\) to \(z\), the shift is bounded by \(2k/h\) in each coordinate. Integrate the gradient, using \(\int_0^1|\log((1-t)U_j+t z_j)|\,dt\le1+|\log U_j|\). The expectation of \(-\log U_j\) is \(\psi(Q)-\psi(q_j)=O(1+\log k)\), by differentiating the beta integral. This proves the claim after enlarging \(C\). The sample corrections add \(O(C^k/h)\) by telescoping.

The coefficient in (1) differs relatively from its continuum value by at most \(d(d+1)/h\) for \(m\ge d\), by multiplying the factors \(1-(q_i+j)/h\), each in \([0,1]\). The same estimate absorbs a missing term when \(m<d\). In the odd divided equation for \(m\ge1\), first cancel the factor \(s-\epsilon/2\) in all nonlinear products against \(G\). Its quotient is analytic uniformly for small \(|s|\) and differs from \(G_-(s)/s\) by \(O(1/h)\). Indeed use the divided difference of \(G(\alpha,x)\) from \(x=-\sqrt{1-\epsilon}\) to \(x=-(1-\epsilon)^h\), and
\[
 \frac{\sqrt{1-\epsilon}\,(1-(1-\epsilon)^m)}{m\epsilon}
 =\sqrt{1-\epsilon}\int_0^1(1-t\epsilon)^{m-1}\,dt.
\]
At \(\epsilon=s/h\) this last integral with prefactor differs from \(\int_0^1 e^{-ts}dt\) by \(O(1/h)\) on the disk, by expanding the log. Its value at zero is one. All other scalar factors are analytic with the required uniform comparison by the implicit rate and the same expansion of the delay. The product after canceling one factor satisfies the identical relative estimate with the first factor omitted.

### 4. Canceling the first local bias

Use the first jets of the actual normalized grids at fixed \(n\), with \(h=n/2\) fixed and \(s=\epsilon h\). In each component define
\[
 d_n=\left.\partial_\epsilon\{V_n^\epsilon-V(\epsilon h)\}\right|_{\epsilon=0}.
\]
The exact grid entries at fixed \(n\) extend analytically to zero. This follows by induction in the scaled equations, with the odd divisor canceled as in Part III.3. At \(n=1\) the normalized value of \(P\) is \(\exp[-s(\rho\log h+b)]\) and \(A=c(z)P\). The apparent logarithms of the mesh cancel exactly in the normalization. In the following formulas \(A_0,K_0\) are the intercepts and \(A_1,K_1\) the slopes of §349.

At odd \(n=2m+1\) one has
\[
 d^P_n=\rho h\big(2H_{2m+1}-H_m-2-\log h+\psi(3/2)\big)-b/2,
 \quad d^A_n=A_*d^P_n+A_0-A_1/2 .
\]
At even \(n=2h\), with \(h=m+1\), one has
\[
 d^K_n=\kappa\{\rho h(H_h-1-\log h+\psi(2))-b\}+K_0,\qquad
 d^B_n=0.
\]
Indeed in the odd log the linear term from §348 is \(\rho h(2H_{2m+1}-H_m-2)+b m\). Subtract \(h(\rho\log h+b)\) and the derivative of the limiting log, which is \(-\rho\psi(3/2)h\). In the even log the additional slope \(K_1 h/\kappa\) cancels. For \(A\) and \(B\) use §349. The harmonic number estimate \(H_m=\log m+\gamma_E+O(1/m)\) and \(\psi(3/2)=2-\gamma_E-2\log2\) give \(\sup_n |d_n|<\infty\), including the first jet verified directly.

The corrected approximate grid is
\[
 V^\star_n=V(s_n)+\epsilon d_n .
\]
Its residual in the normalized center equation divided as in Part III.3, and in the normalized width equation using \(t^\star_n\) in the linear term, is \(O(\epsilon s_n)\) uniformly on \(0<s_n\le\delta\). To prove this fix \(n\), replace \(s_n\) by a complex variable \(s\), and set \(\epsilon=s/h\) in all lower inputs. Slots with fractions \(Y_j\) have the same mesh, since their arguments are \(sY_j\) and their half-indices are \(hY_j\). The difference from the limiting equation is analytic with sup norm \(O(1/h)\) on a common disk by Part III.3, the absolute factorial majorant and bounded \(d_n\). The zeroth and first Taylor coefficients vanish identically because every corrected input matches the exact analytic grid to those orders. Cauchy's inequality on a smaller disk therefore gives \(O(s^2/h)=O(\epsilon s)\). This uses the exact finite-index jet identities, not a passage through a nonuniform limit. At \(n=1\) use the exact normalized initial condition. The center error there is \(O(\epsilon^2)\).

### 5. The critical marginal and the discrete error bound

Shrink \(\delta\) as needed. Both the true normalized grid and its approximation are within \(O(s)\) of the vector of leading constants uniformly for \(0<s\le\delta\). For the true grid, use §348 after the normalization in Part III.1, the bounded correction formulas in Part III.4, and the \(O(s^2)\) log remainder. The width estimates follow by §349, using the uniform positive lower bound on \(K/[P^2]\) in the notation there. Take \(\delta<.001\) and the rate sufficiently close for §322 throughout this initial block.

Let \(D_n\) be the maximum absolute discrepancy of the two coordinates through index \(n\). Write \(p_m=|P^\epsilon_{2m+1}-P^\star_{2m+1}|\). Compare on the same mesh, using the normalized product (1) on both sides and the same grid coefficients. An error in a product of degree \(n\) costs at most \(C^k s^d D_{n-1}\) before dividing by the odd divisor. The width remainders satisfy
\[
 |\Delta C_n|,\ |\Delta B_n|\le C s_n(D_n+\epsilon)
\]
on the respective parities. This follows from \(c_--A_*=O(s)\) and \(c_+=O(s)\), where these symbols now use the actual grid multipliers. For \(R=K-\kappa{\cal P}_\epsilon(P,P)\) the even equation gives \(|\Delta R_n|\le C s_n(D_{n-1}+\epsilon)\) by cancellation of the leading quadratic, with \(\Delta C\) only at smaller indices. The true signed remainders and the corrected ones are \(O(s_n)\), since the normalized product of two odd unit functions is \(1+O(s_n)\) by the entropy bound in Part III.1. The signed subtraction uses the full product. Consequently
\[
 D_{2m}\le C\max_{i<m}p_i+C s_{2m}(D_{2m}+\epsilon).
\]
Absorb the second term in \(D_{2m}\) by decreasing \(\delta\).

In the odd equation divide first by \(s-\epsilon/2\) as in Part III.3. Products with \(d\ge2\) then gain \(s\). In the remaining terms substitute \(A=A_*P+C\), \(K=\kappa{\cal P}_\epsilon(P,P)+R\). Any term containing \(C,B,R\) costs at most \(C' s(D_{2m}+\epsilon)\) in the error by the signed bounds. Scalar variations from their critical constants cost \(O(s)\) in the multipliers, including the odd divided factor by the integral in Part III.3. By associativity the pure cubic has normalized multiplier \(2Wl^2=1\) at leading order. Its probability distribution is the three-slot law with \(m-1\) free label units and weights \(C_i C_j C_k\) for \(i+j+k=m-1\). The entropy tilt differs from one by \(O(s)\) uniformly and both nondifference slots equal \(1+O(s)\). Thus, for \(m\ge1\),
\[
 p_m\le \frac{3}{2mC_m}\sum_{i<m}C_i p_i
       +C\epsilon m\left(\max_{i<m}p_i+\epsilon\right).             \tag{2}
\]
The exact marginal in (2) is critical. Bounding it by a fixed multiple larger than the displayed coefficient would change the final power of the mesh.

Set \(Z_m=\sum_{i\le m}C_i p_i\), and call the last term in (2) \(r_m\). Then
\[
 Z_m\le(1+3/(2m))Z_{m-1}+C_m r_m .
\]
Since \(C_m\asymp(m+1)^{-1/2}\) and \(\prod_{i=j+1}^m(1+3/(2i))\le C((m+1)/(j+1))^{3/2}\), iteration followed by (2) yields
\[
 \frac{p_m}{m+1}\le C p_0+C\sum_{j=1}^m\frac{r_j}{j^2}.
\]
For \(W_m=\max_{i\le m}p_i/(i+1)\) we have \(\max_{i<j}p_i\le j W_{j-1}\), so
\[
 W_m\le C\epsilon^2(1+\log(m+1))+C\epsilon\sum_{j=1}^m W_{j-1}.
\]
The discrete Gronwall factor is bounded by \(e^{C\epsilon m}\) on the block. This proves
\[
 |V^\epsilon_n-V(s_n)-\epsilon d_n|\le
 C\epsilon s_n(1+\log(n+1)),\qquad 0<s_n\le\delta,                 \tag{3}
\]
using the signed estimates also for the widths and even center. The uncorrected normalized difference is bounded by \(C\epsilon(1+s_n\log(n+1))\) there. The singular odd factor in the original variables is the reason for stating (3) in normalized coordinates.

### 6. Continuation and the observables

On \(\delta\le s\le S\) return to the two-row matrix. Insert the limiting normalized grid samples into the actual normalized equations, with no correction. The residual is uniformly \(O_S(\epsilon)\). This follows from the real-interval quadrature estimate of Part III.3, the compact lower bound on \(s\), and the smooth rate dependence. The scalar and matrix factors on the compact annulus differ by \(O_S(\epsilon)\). Pair the comparison with the previously established error on \(s\le\delta\), which in normalized coordinates is bounded by \(C\epsilon\log(e/\epsilon)\) even at the very first nodes.

On each new strip beginning at \(a\ge\delta\), with width \(r<a\), at most one argument belongs to the unknown strip. When such a slot occurs, its complement is at most \(r\). In unnormalized coordinates the sum of the remaining kernel over this interval is \(O_S(\sqrt r+r+\sqrt\epsilon)\) by the product estimates of §360. On the annulus the grid weights, their reciprocals and the tilt are bounded. The coefficient of the unknown normalized sup error is therefore less than \(1/2\) for sufficiently small \(r\) and mesh. The forcing error from the known slots is at most \(C_S\) times the previous normalized error by (1), even when one slot is near zero. Use finitely many strips, taking the known normalized entries bounded by the continuum sup plus one at each step for sufficiently small mesh. This proves the claimed rate for normalized \(a,t\) on the full interval. Apply the same product estimate to the explicit entire observable \(J\) on the annulus. Finally the odd weight ratio \(b^\epsilon_{1,m}/b_1(s)\) equals \(1+O_c(\epsilon)\) on \(s\ge c>0\) by Stirling, and the even weights are equal. This proves the assertion in the original tilted variables.

**Limits of the refinement.** Formula (3) resolves the fixed-index mismatch, and the annular bound quantifies the convergence step in Theorem 84. It neither proves that the logarithm is necessary nor gives uniform constants on an unbounded interval. A positive compact interval of any verified limiting profiles transfers to strictly positive discrete coefficients on that interval for all sufficiently small mesh. A quantitative rate with unspecified constants still does not supply an executable cutoff in \(\lambda\).

