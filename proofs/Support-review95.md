# Audit of the support and the optimal feedback coefficients

Working proof for edition 95. Line counts include blank lines. The first two sections audit the unchanged [Powers94](../paper/Powers94.tex) and [Feedback94](../paper/Feedback94.tex). The remainder gives an independent proof of strict signs at the tie, a positive discrete moment representation from site zero and sharp two-sided rates for prescribed and free feedback there. The numerical component uses [Sheet95.py](../computations/Sheet95.py) with [finite93.py](../computations/finite93.py) and [proposals93.json](../computations/proposals93.json) in the same directory. Run `python -B -S Sheet95.py`. The proof uses arithmetic over absolutely summable power series. The script checks finitely many inequalities. The analytic deductions below need separate scrutiny. This is a working computer-assisted argument without end-to-end formal verification.

## Theorem 51

* Powers94 lines 1–23. With the physical polynomial monic of degree at most d the last free lag N includes all d seeds. A smaller degree can be padded by multiplying by a power of the variable. This preserves the recurrence on the entire required range. The assertion at each fixed rate is distinct from the stronger tie assertion. In particular an infinite support does not by itself prove a gap bound.
* Lines 25–33. Normal convergence on a complex polydisk suffices for the analytic map into the space of null sequences, since each homogeneous term has positive degree and each coordinate involves only three inputs. The constant derivative splits into a diagonal and a perturbation of strictly smaller operator norm by §197. One needs the whole late suffix to lie in the implicit-function neighborhood, which follows from convergence to the stationary triple. The Koenigs estimate uses \(\theta^2/|z|<1\). The derivative of the inverse is one and the first possible difference in degree \(n>1\) would be multiplied by the nonzero \(z^n-z\).
* Lines 35–50. At a perturbed root \(u+w\) the normalized linear terms are \((1-u-w)x(t)+r(u+w)x(zt)\). Subtraction of the unperturbed exponential gives the stated signs. The two changing negative intervals have hat integrals with quadratic terms of opposite signs. Equivalently, if \(U,V\) are the two actual switch coordinates and primes here mean evaluation at \(zt\), then \(V^2-U^2=1-V'(2-V')+U'(2-U')\). This check also fixes the sign in the coefficient solver below.
* Lines 52–61. Under the algebraicity hypothesis take \(K=\mathbb C(t,x(t),x(zt),x(z^2t))\). It has transcendence degree one over \(\mathbb C\). The affine exponential coefficients belong to K, regular at zero. The remaining rational basis, multiplied throughout by the common nonzero \(-\lambda\), is independent modulo constants since all the shifts vanish at zero. Ax's one-variable assertion applies with nonzero derivative rank one. Adding K to the generated field does not decrease its transcendence degree. The enlarged field is generated over K by at most e elements, so equality gives independence over K. This step would fail if the coefficient field itself required a second transcendental generator.
* Lines 63–70. All coordinates of the linear forms in the chosen basis are rational, so proportionality over K would already give rational proportionality. For a negative exponent the cleared identity has a nonconstant product equal to one. For a positive exponent comparison of degrees gives equality of the exponents, hence equality of shifts, with no root-of-unity ambiguity. The nonzero slopes and distinct constant slopes for different switch labels exclude the first possible coincidence. A centered series invariant under substitution by z must vanish. The remaining distinct irreducibles admit no multiplicative relation. The row polynomial has a separate nonzero square for each surviving variable. In particular deleting identically zero shifts cannot delete the whole obstruction.
* Lines 72–85. The normalized switch and row equations use no independent exponential scale. The linear row divisor is a nonzero scalar multiple of \(a+bz^n+ra z^{2n}\). Its roots are the two claimed values. At the tie the formula for h and Hermite–Lindemann exclude algebraic s, and the simple zeros at \(1,-1\) exclude a rational square. Evaluation is therefore a field embedding with the selected square root. A formal identity at the tie does extend to that symbolic field. In particular the degree-one compatibility is exact.
* Lines 87–98. The path \(s\to0\) is only a specialization in the field, since h would be negative there. The lower equation has linear divisor \(1/3\). The upper equation divided by s has divisor \(1+1/3\), using \(1-u_+=s/[2(1+s)]\). The remaining hat equation after division by s gives \(2W_+=W_-+W_-(-t/2)\). Substitution into the upper switch recovers the printed equation for b. The dependence on the new coefficient has factor \(1+2(-1/2)^n\), nonzero for \(n\ge2\). These limiting divisors allow induction using equations regular at s zero. Simply substituting in an arbitrary quotient in the field would not suffice.
* Lines 100–119. The powers in differentiating the two exponentials give factors four and eight in the internal products. In the first recurrence \(-3w_n-u_n=-4(2^{n-1}+(-1)^n)\). For \(m=n-1\ge1\) the divisor and the truncated binomial sum \(2^m-1\) are odd. Both inductions take place in rationals with odd denominator. This proves nonvanishing, with no quantitative lower bound from parity alone. The endpoint argument concerns each fixed jet separately. At zero the unscaled kernel has removable singularities and simple roots. At onset the two characteristic roots remain distinct. Analyticity with only finitely many divisions gives a meromorphic extension of each jet, so an infinite discrete zero set in the open interval could not accumulate at the endpoints either.

## Theorem 52

* Feedback94 lines 1–20. The displacement multiplicity is one plus the indicator of a free pole. At fixed last lag an increase by one in the fixed order shifts B by minus one. The ratio of excesses is \(O(\mu^{2N})\) since the successive supported powers differ by at least one. The constants in this comparison can depend on the two fixed orders and the rate.
* Lines 22–32. Absolute convergence permits exchanging the monic polynomial with the sum for the polygon. The first required tap index is \(B+1\) and the polygon recurrence begins at B. This includes degree padding by roots zero. Keeping the first d terms with their true amplitudes is feasible at the upper scale by §248. A bound at any fixed site comes from positive local curvature and linear continuation of the tangent bound outside a fixed ball.
* Lines 34–47. The norms of trial polynomials need not be bounded initially. Interpolating the polynomial minus the monomial of degree d at the fixed nodes first gives a bound by one plus the maximum of its values there. The strictly positive exponent \(k-n_{d-1}\) then gives absorption. Sign changes on disjoint intervals about the distinct simple limit roots recover d real simple nonzero roots and exclude every padded smaller degree. Root distances are controlled after dividing by the other factors bounded away from zero. This argument alone gives no bound uniform in d.
* Lines 49–60. With the recovered roots the perturbed Vandermonde inverse is bounded. The second-order pole error has exponent \(2k-n_j>k\), including the constant mode. The denominator \(\alpha_j\) is required when differentiating \(t_j^i\). The omitted true mode contributes \(+\gamma_k\) to trial minus true polygon since the latter is the constant minus the centered height.
* Lines 62–69. Finite windows of nonnegative tangent remainders permit passage to the quadratic limit, followed by increasing windows. The seam is retained once under reflection. The varying error functions have the independent simple fractions and the permitted double fractions since all nodes are nonzero. The backward shift and its convergent Neumann inverse for \(I+\xi S^*\) preserve this space. Orthogonal projection of the surviving reproducing kernel onto \(\Theta H^2\) gives the displayed positive constant.
* Lines 71–86. The choice \(1<M<r^{-1/2}\) controls both the perturbed powers and the summable envelope, even if a normalized root exceeds one. The global upper estimate follows locally from the Hessian and elsewhere from Lipschitz growth. At distance l to the left the unweighted displacement factor \((rz)^l\) gives weighted factor \((sz)^l=(-\xi)^l\). Cutting at the fixed origin leaves an exponentially small summand. The right-only estimate there is sufficient.
* Lines 88–93. After factoring out the leading positive power, all other coefficients together are \(O(|v|)\), uniformly over the infinite right tail by strict modulus separation. Interior heights up to the first right site give seam positivity. Fixed origin and physical decay give both moments. These are the reasons the upper trial is admissible for every noise width.
* Lines 95–108. Every extracted leading error must equal the unique minimizer. At the pole \(x=1/h_j\), multiplying \(h_jx/(1-h_jx)^2\) by the squared denominator leaves one. The backward shift contributes the stated factor \(1+\xi h_j\) and only a simple additional term. None of the remaining factors can vanish. When all multiplicities are two, \(1-h/h_j>0\) and all the squared factors are positive. The residual sign is precisely the sign of \(\gamma_k\).
* Lines 110–121. The printed leading constants are for fixed order. Their dependence on the newly freed factor has the same sign and ordering as the projection comparison. These numerical sizes alone cannot justify extrapolation to growing order.

No invalidating step was found in either proof. The following stronger result is independent of the Ax and arithmetic arguments at the tie.

## A two-sheet proof of quantitative signs at the tie

Write \(L=\lambda_0,\ r=e^{-L},\ s=\sqrt r,\ z=-\mu,\ A=L^{-2}-q_\lambda,\ Q=L^{-2}/A,\ a_*=103/1000\). In this section X denotes the normalized centered germ
\[
 X(w)=\phi(-A a_* w)/A.
\]
Let \(U(w),V(w)\) be the two absolute switch locations. At zero their values are \(u=1/(2+2s),v=u+1/2\). Set \(Z(w)=X(zw)\) and \(J(w)=1-V(zw)(2-V(zw))+U(zw)(2-U(zw))\). The equations of §241 become
\[
 Qe^{-LT}-1+(1-r-X+rZ)T+X=0\quad(T=U,V),
 \qquad V^2-U^2-J=0,\qquad Q=(1-u+ru)e^{Lu}.
\]
The following strict bounds will be proved for some
\[
 0.908351084186289487<\rho<0.908351084186289488.
\]
Every positive-degree coefficient \(X_n\) is negative. Put \(b_n=\binom{2n}{n}/[4^n(2n-1)]\). Then
\[
  .20< \frac{-X_n \rho^n}{b_n}<.30\qquad(n\ge48),
  \qquad
  \lim_{n\to\infty}\frac{-X_n \rho^n}{b_n}>0.
\]
In particular \((-1)^{n+1}\gamma_n>0\) for every n and \(|\gamma_n|\asymp(A a_*\rho)^{-n}n^{-3/2}\).

### Two systems regular on the closed disk

Use the complex algebra of power series with absolutely summable coefficients on the unit disk. Its norm is the sum of absolute coefficients. Use maximum norm for vectors and the row-sum norm for matrices. Substitution of zw for w has norm at most one, and at most \(\mu^{48}\) on series vanishing through degree 47.

For the first system, called small in the program, solve the displayed equations for the shifted triple \((U(zw),V(zw),X(zw))\) as functions of w. Thus its own right-hand inputs are shifted once more. Prescribe the first 48 coefficients of each component exactly from the analytic germ. In inputData the unshifted coefficients are computed successively. For \(E=Qe^{-LT}\) use \(E_0=1-(1-r)T_0\) and
\[
 E_n=-\frac L n\sum_{i=1}^n iT_i E_{n-i}.
\]
Each switch equation gives \(T_n\) affine in \(X_n\). Use \(X_1=-a_*\) and for \(n>1\) solve
\[
 (1-z^n)[w^n](V^2-U^2)+2z^n(V_n-U_n)=0.
\]
All divisions are checked by interval exclusion of zero. The first-order identity holds by §243. The script checks \(X_n<0\) for \(1\le n<48\) before multiplying by \(z^n\). The rate is bracketed by opposite signs in the tie equation from §198 and the square root is bounded by integer square roots. All of these finite jet calculations use the integer intervals of finite93 at scale \(10^{108}\). In particular the rate digits in the input are only a proposed center.

For the second system treat the now known Z and J as fixed. Resolve the two sheets by introducing six series \(m,l,k,x,y,D\). In the algebra obtained by adjoining \(W^2=D\) use
\[
 U=m+W,\qquad V=l+kW,\qquad X=x+yW.
\]
Both signs of W must solve the equations. Set \(B=1-r-x+rZ\). For \((a,b)=(m,1),(l,k)\) put \(T=L^2b^2D,\ E=Qe^{-La},\ C(T)=\cosh\sqrt T,\ H(T)=\sinh(\sqrt T)/\sqrt T\), defined by the entire series. Write \(P=EC(T),\ R=-LbEH(T)\). The two equations for each switch and the remaining two equations are
\[
 P-1+Ba+x-byD=0,\quad R+Bb+(1-a)y=0,
 \qquad l^2-m^2+(k^2-1)D-J=0,\quad lk-m=0.
\]
There is no division by W here. For checking the Jacobian used in pair, the derivatives of \((P,R)\) with respect to \(a,b,D\), respectively, are
\[
 (-LP,-LR),\qquad(-LD R,-LP),\qquad
 (L^2 b^2 E H/2,-L^3 b^3 E H').
\]
Thus the second system stays analytic even at the impending branch point.

### Validation of the two solutions

Sheet95 represents a series by an integer list through degree at most 172, in units \(1/S\) for \(S=10^{70}\), and one absolute norm error in the same units. Sums pad with zeros. In a product of nominal series p and q with respective norm errors e and f the additional error before truncation is at most \((\|p\|+e)f+e\|q\|\). Discarded convolution coefficients are charged in absolute sum and rounding costs at most one unit per retained coefficient. Positive integer division rounds the error upward and charges the coefficients separately. Shifts use separately enclosed powers of z and retain the unamplified input error. The exponential through degree 96 and \(C,H,H'\) through degree 48 are evaluated by Horner's method. For argument norm below four, twice the first omitted absolute term bounds the discarded series by the term ratios. The script checks this costs less than one unit. Proposed decimal expansions, a proposed second branch and proposed inverses have no evidentiary role beyond suggesting rational polynomials.

Let F be the equation vector of the current system, c the center, H its matrix of unshifted partial derivatives at c, and Y the proposed left inverse. For small take the exact fixed jet followed by the proposed rational coefficients and then zeros. Its difference from the proposal is covered by the sum of the individual coefficient enclosure radii and center differences. In pair take the proposed rational polynomial as center. The following are checked upper bounds, with \(\|c\|<1,\ \|Y\|<30\) in both cases.

| System | \(\|I-YH\|\) | \(\|F(c)\|\) | Radius |
|---|---|---|---|
| small | \(10^{-38}\) | \(10^{-39}\) | \(10^{-34}\) |
| pair | \(10^{-29}\) | \(10^{-33}\) | \(10^{-24}\) |

For small the derivative contribution omitted from H on the fixed-jet subspace is at most \(8\mu^{48}<8\cdot10^{-8}\) by differentiating J and the shifted X term. For pair there is no omitted derivative. For clarity, throughout a ball of radius \(1/10\) around either center, \(\|F''\|\le10^9\) suffices. Indeed apply the two-direction Cauchy estimate on circles of radius \(1/10\) for two directions of norm at most one. All varying components there have norm at most 1.3, and \(L,Q<2,\ r<1\). Thus the exponential has norm at most \(e^{2.6}\), the hyperbolic functions C and H at most \(e^{2(1.3)^{3/2}}<e^3\), and fixed J has norm at most seven. Direct substitution bounds every component by \(10^6\) and the estimate costs a factor 100.

It follows that the map \(c'\mapsto c'-YF(c')\) has Lipschitz constant below one half in the recorded closed ball and its center displacement is below half the radius. In small the first 48 coefficients of F vanish exactly throughout the affine subspace, so the map preserves that subspace. In both cases \(Y(0)\) is invertible since its product with \(H(0)\) is within one of the identity. Thus multiplication by Y is injective on series and the fixed points solve the actual equations. Conjugation preserves the equations, centers and iteration, so the solutions are real. The first solution agrees coefficientwise with the shifted germ by the nonzero divisors of §243.

For the second solution choose the positive square root of \(D(0)>.19\). The three reconstructed constant values are checked within \(10^{-17}\) of \((u,v,0)\). For fixed shifted inputs at zero the first system has ordinary Jacobian \(H(0)\) at \((u,v,0)\). Its inverse has norm below 31. The same second derivative bound and the mean value estimate exclude a second zero within \(10^{-17}\). Therefore the constants are exact and the usual analytic implicit function theorem with the fixed shifted inputs identifies this sign with the actual germ. In particular guessing a different second branch cannot introduce a spurious first branch.

### The dominant root and the signs

The script evaluates D at the endpoints of the displayed interval for \(\rho\), with the full norm uncertainty, and gets respectively positive and negative values. Choose a real zero there. For \(G=D/(1-w/\rho)\) use
\[
 G_i=-\sum_{j>i}D_j\rho^{j-i}.
\]
This identity follows by telescoping and \(D(\rho)=0\). The linear map on the right costs at most \(\rho/(1-\rho)<11\) in norm. The program uses backward recursion for the polynomial coefficients and charges eleven times the original error. It checks a polynomial p of degree at most 30 with
\[
 2p_0-\|p\|>1/3,\qquad \|p^2-G\|<10^{-8}.
\]
Hence \(\|p^{-1}\|\le3\). The binomial series for \(p\sqrt{1+(G-p^2)/p^2}\) gives the positive-at-zero square root with norm distance from p at most \(3\cdot10^{-8}/(1-9\cdot10^{-8})<10^{-7}\). In particular G is invertible throughout the closed disk. The zero at \(\rho\) is simple and unique there. We have
\[
 X(w)=x(w)+h(w)\sqrt{1-w/\rho},\qquad h=y\sqrt G,
\]
where the verified inequalities are
\[
 .248<h_0<.249,\quad \sum_{j>0}|h_j|<.044,\quad
 \sum_{j\ge13}|h_j|<.00002,\quad
 \sum_{j\ge48}|x_j|<10^{-8}.
\]
The coefficient of degree n in \(\sqrt{1-w}\) is \(-b_n\) for \(n\ge1\). The central binomial coefficient is at least \(4^n/(2n+1)\), giving \(b_n\ge1/(4n^2)\). For \(n\ge48\) and \(1\le j\le12\) the ratios \(\rho^j b_{n-j}/b_n\) are at most one, since each step multiplies by \(\rho m/(m-3/2)\) with \(m\ge37\). As j increases these step ratios increase, so the maximum over \(0\le j<n\) occurs at an endpoint. Both endpoints and \(\rho^n/b_n\) are bounded by 120 using \(4n^2(.91)^{n-1}<120\), checked at 48 and decreasing. Consequently
\[
 \left| -X_n\rho^n/b_n-h_0\right|
 < .044+120(.00002+10^{-8}) < .048 .
\]
The tail allowance includes the term \(h_n\) from the constant of the square root. This proves the stated bounds. For fixed j the ratio tends to \(\rho^j\). Dominated convergence and \(\rho^n/b_n\to0\) give the actual limit \(h(\rho)>0\). The singularity is genuine. Stirling's formula now gives the asserted scale.

## Reaching the fixed origin

The distinction between eventual and initial moments is essential. The remaining checks give
\[
 x_0+\sum_{j>0}|x_j|<-.15,\quad \|Z\|<.07,\quad
 0<U(zw)<1,\quad |V(zw)|<1 \quad(-1\le w\le1,\ w\text{ real}),
\]
and \( .12<Q-1=q_\lambda/A<.13,\ .66<A<.68,\ C>.14\), where C is the box bound of §70. The shifted lower switch uses twice the constant term greater than its absolute coefficient sum. The upper switch uses norm below one. The analytic X decreases strictly on \([0,\rho)\) from zero by its coefficient signs. At \(\rho\) its continuous value \(x(\rho)\) is below \(-.15\). There is a unique \(w_*\in(0,\rho)\) such that \(X(w_*)=-q_\lambda/A\).

Consider the real segment \([-\mu w_*,w_*]\). The shifted quantities agree with the actual continued branches there by identity near zero and analyticity. The heights \(q_\lambda+A X(w)\) are in the box, strictly positive except at \(w_*\). For negative w this follows by writing \(w=zt\) with \(0<t\le w_*\) and using the bound on Z. The next height \(q_\lambda+A Z(w)\) lies strictly between .03 and .14. Moreover \(J=(1-V(zw))^2+U(zw)(2-U(zw))>0\). Hence the two real continued switches cannot collide, since \(V^2-U^2=J\). They cannot exit the unit interval at an endpoint with strictly positive kernel. Starting at \(u,v\) both therefore remain strictly inside for \(w<w_*\) on the segment. At \(w_*\) the left kernel endpoint is zero. Strict convexity and distinct switches force \(U=0<V<1\). All the signed hat equations are consequently valid along the orbit \(w=z^i w_*\), including the first equation by continuity. The box, convexity and uniqueness in §§70 and 147 identify the constructed heights with the actual optimum.

For the unshifted polygon from site zero this proves
\[
 Y_i=L^{-2}-X_i^{\rm actual}=\int t^i\,d\nu(t),\qquad
 \nu=\sum_{n\ge0}c_n\delta_{z^n},\qquad
 c_0=A,\quad c_n=-A X_n w_*^n>0\quad(n\ge1).
\]
With \(\theta=w_*/\rho\in(0,1)\) one has \(c_n\asymp\theta^n(n+1)^{-3/2}\). Both signs of the support nodes occur. The masses are all positive, including at the node one. In fact \(c_n/(\theta^n n^{-3/2})\to A h(\rho)/(2\sqrt\pi)\). As a consistency check \(\sum c_n=L^{-2}\) is the required polygon value at the origin.

## Matching growing-order bounds at the tie

Let \(\mathcal F_{0,N}\) allow every monic real recurrence of degree at most N from the first tap, and let \(\mathcal P_{0,N}\) be the prescribed price in §250. Both are excesses in physical units. The following equivalences hold as N grows, uniformly over all noise widths,
\[
 \boxed{\displaystyle
 \mathcal P_{0,N}\asymp c_N^2 r^N\mu^{N(N-1)},\qquad
 \mathcal F_{0,N}\asymp c_N^2 r^{2N}\mu^{2N(N-1)}.}
\]
The constants depend on the rate. In particular the free case doubles the leading quadratic coefficient of minus log excess, and both formulas include the exponential factor \(\theta^{2N}\) and the order \(N^{-3}\) factor. The order counts feedback coefficients and last lag as in §240. These are exact-arithmetic infima.

### Prescribed case

Take \(P_N(t)=\prod_{j<N}(t-z^j)\). For \(n\ge N\) the sign of \(P_N(z^n)\) is independent of n since every factor is \(-z^j(1-z^{n-j})\). Its magnitude is between fixed positive constants times \(\mu^{N(N-1)/2}\) by the two products \(\prod_{j\ge1}(1\pm\mu^j)\). Since \(\sum_{n\ge N}c_n\asymp c_N\), the residual at site zero is comparable in magnitude to \(c_N\mu^{N(N-1)/2}\) and each subsequent residual is bounded by the same quantity times a constant. Theorem 53 now gives the first equivalence.

### Free lower bound with no polynomial loss

Write \(h_j=sz^j\) and \(M_{il}=s^{i+l}Y_{i+l}\) for \(0\le i,l\le N\). For every polynomial p of degree at most N with real coefficient vector also denoted p,
\[
 p^T M p=\sum_{j\ge0} c_j p(h_j)^2.
\]
The Lagrange polynomial \(\ell_j\) for the jth node among the first \(N+1\) satisfies
\[
 \|\ell_j\|_1\le
 C s^{-N}\mu^{-N(N-1)/2}\mu^{(N-j)(N-j-1)/2}.
\]
Indeed the numerator coefficient norm is bounded by \(\prod_{m\ge0}(1+s\mu^m)\). The denominator has lower bound
\[
 s^N \mu^{j(j-1)/2+j(N-j)}
 \prod_{m\ge1}(1-\mu^m)^2.
\]
This gives the estimate after collecting exponents. By interpolation, weighted Cauchy–Schwarz and \(c_j\ge c\,c_N\) for \(j\le N\),
\[
 \|p\|_1^2\le(p^T M p)\sum_{j=0}^N\frac{\|\ell_j\|_1^2}{c_j}
 \le\frac{C}{c_N s^{2N}\mu^{N(N-1)}}p^T M p .
\]
The sum of the residual powers \(\mu^{m(m-1)}\) is bounded independently of N. This use of the coefficient one-norm avoids losing a factor of N from summing repeated Hankel entries.

For any trial \(\widetilde Y\) the matrix \(\widetilde M\) is singular by the polygon recurrence of §246, with the scaling by s absorbed into the polynomial. Choose a nonzero real null vector p. Then
\[
 0<p^T M p=p^T(M-\widetilde M)p
 \le\|p\|_1^2 \max_{0\le i\le2N} s^i|Y_i-\widetilde Y_i|.
\]
Combining the last two displays forces a weighted site error of at least \(c\,c_N s^{2N}\mu^{N(N-1)}\). If any unweighted error on these sites exceeds one, the convex lower bound in §252 costs at least a constant times \(r^{2N}\), already sufficient. Otherwise apply its quadratic part to the largest weighted error. This proves the second lower bound with no real-root assumption on trial poles.

### Free upper bound by positive Gaussian quadrature

On polynomials of degree less than N in \(L^2(\nu)\) compress multiplication by t orthogonally. This real symmetric operator T has cyclic vector one since \(T^j1=t^j\) for \(0\le j<N\). Its N eigenvalues \(\tau_j\) are simple and in \((-\mu,1)\) by the Rayleigh quotient and infinite support. The spectral weights \(a_j\) of one are strictly positive. For \(0\le i\le 2N-1\), split i into exponents at most N and \(N-1\) and take the inner product of the two powers on one. The degree N power is the orthogonal projection of \(t^N\), so
\[
 \widetilde Y_i=\sum a_j \tau_j^i=Y_i
\]
on that whole interval. The monic \(p_N(t)=\prod_j(t-\tau_j)\) is orthogonal to every polynomial of degree below N by this exactness. The physical recurrence has roots \(r\tau_j\) and can be used from the first tap. Moment matching through \(2N-1\) is a property of its coefficients and seeds.

An orthonormal eigenbasis \(f_j\) of T gives a uniform bound on the denominator,
\[
 \sum_j|\tau_j|\le\sum_j\int |t||f_j(t)|^2 d\nu(t)
 \le\sum_{m\ge0}\mu^m .
\]
The second inequality is Bessel applied to the normalized indicator of each atom. On \(|w|=s\) the modulus of \(\prod_j(1-w\tau_j)\) is at least \(\exp[-s/((1-s)(1-\mu))]\) by the logarithm bound. Monic least squares gives
\[
 \int p_N^2\,d\nu \le \int P_N^2\,d\nu \le C c_N\mu^{N(N-1)} .
\]
For the generating error, integrate the polynomial \((p_N(1/w)^2-p_N(t)^2)/(1-wt)\) of degree at most \(2N-1\) by the exact rule. Rearrangement yields
\[
 \sum_{i\ge0}(Y_i-\widetilde Y_i)w^i
 =\frac{w^{2N}}{\prod_j(1-w\tau_j)^2}\int\frac{p_N(t)^2}{1-wt}\,d\nu(t).
\]
Parseval on \(|w|=s\) bounds the squared weighted error by \(C(c_N s^{2N}\mu^{N(N-1)})^2\). The global upper tangent bound of §248 applies on the changed late cells, with fixed origin and all initial sites unchanged.

Finally the rule is admissible for arbitrary noise widths. It has finite absolute second moment by physical decay, and the fixed origin and choice of the initial tap give the two affine moments. To see strict tap positivity, let \(b=(1+\mu)/2>\mu\). The polynomial \(((t+\mu)/(1+\mu))^k\) is between zero and one on the support and equals one at 1. Choose k fixed so its supremum on \([-\mu,b]\) times \(\nu(\mathbb R)\) is below \(A/2\). By exactness at least \(A/2\) of the quadrature mass lies in \([b,1]\) for large N. For index \(i\ge1\) the tap divided by a positive common factor is
\[
 \sum_j a_j(1-r\tau_j)^2\tau_j^{i-1}
 \ \ge\ (A/2)(1-r)^2 b^{i-1}-\nu(\mathbb R)(1+r)^2\mu^{i-1}.
\]
This is positive beyond a fixed index, uniformly in N. The finitely many earlier taps coincide with the true positive taps by exactness. This proves the upper bound including the noise term.

## Scope

All displayed strict inequalities for the analytic construction persist in some open neighborhood of the tie by continuity. For this observation use the actual analytic characteristic root z at each nearby rate, since the special radical expression in inputData is tie-specific. Use the exact perturbed initial jet in the first center and retain the remaining rational proposals and inverse matrices. The strict contractions, the endpoint sign brackets and the norm bounds persist. This gives a qualitative extension to nearby rates without specifying an interval. The proof gives no claim throughout the entire subcritical interval, no sharp asymptotic prefactor for the optimized price and no fixed-precision conditioning bound for constructing Gaussian rules. For an odd shift of the origin the masses \(c_j z^{Bj}\) can have mixed signs. The positive-measure proof cannot simply be reused at that shifted origin.
