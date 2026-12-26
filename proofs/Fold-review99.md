# The switch cone, the fold and the first possible obstruction

Review of [Extend98.tex](../paper/Extend98.tex), [Fold98.tex](../paper/Fold98.tex) and [Front98.tex](../paper/Front98.tex). Line numbers include blank lines. I found no blocking error in Theorems 76, 77 or 79 with their stated hypotheses. The implicit equations use normalized height \(Y=1-X\). The \(J\) denoting a starting site in the moment results is unrelated to the Jacobian series \(J(w)\). I use \(r=e^{-\lambda}\), \(\mu=-z\) and \(0<\lambda<\lambda_c\). Rates are fixed unless an interval is specified.

## 76. The wider cone

* **Extend98, 1–8.** From §309 a lower bound \(R_n\ge .937\) implies \(t_n/a_n\le1/.937<1.07\). On the small-order box, \(\partial_c[(1+c(\delta+H))/(c+H)]=(H(\delta+H)-1)/(c+H)^2<0\), and the numerator of the derivative in \(H\) is \(c^2-1-c\delta<0\). The function increases in \(\delta\). Thus the indicated endpoints are valid, including the dependence of \(\eta\) on \(c\).
* **10–15.** The initial computation recovers \(a_n=2(V_n-U_n)\), \(t_n=-2(U_n+V_n)\). Normalizing the argument divides both by \(a_1^n\), preserving every homogeneous inequality. No division by the unknown width occurs before the base test.
* **17–23.** The two endpoint terms of \([at]_{n-1}\) have total \((b_1+b_{n-2})a_{n-2}\). The denominator \(Q_{n-1}-b_{n-1}\) is positive by that convolution. Hence \(\omega\) is indeed an upper bound, and the term at \(i=1\) in the oriented sum pays for \(i=2\). The lag-one and lag-two terms are distinct here. In this sum the reflected pair has its own slope and has no additional deficit.
* **27–32.** The homogeneous order-\(m\) term with \(j\) center factors from §309 has divisor \(j!(m-j)!\). Averaging their placements introduces \(e_j/\binom mj\) and leaves the divisor \(m!\). Symmetry permits one distinguished vertex coordinate in \([L,U]\) since \(n\ge13>2m\) for \(m\le6\). Every reduction of a pair in the convolution bound is made while some other positive index remains. All consumed degrees are below \(n\).
* **33–38.** The contribution from one \(m\) can have either sign. Multiplying its interval by an unknown nonnegative weight at most \(M^{m-2}/L\) requires the hull with zero. For \(m\ge7\) the absolute majorant is \((\alpha M)^{m-2}2^me^\alpha(m+1+\alpha k)/(gL m!)\). Its next-to-current ratio is at most \((2\alpha M/8)(9/8)\). Direct differentiation gives the stated parity expansion for \(S^{(j)}\), with a tail bounded using \(\alpha<.1\).
* **40–44.** In \(C_i\), reorient each ordered pair to put a slope from an index at least three first, retaining both occurrences of a pair of unequal indices. Denote its weight by \(a_pa_q(b_p+b_q)/2\). The weights add to \(A_i\). A quotient separately linear fractional in \(u,v\) and with denominator \(u+v>0\) has its extrema at vertices by fixing one variable at a time.
* **48–57.** Summing the \(C_i(y)\) term recovers each ordered triple once. The reflected term yields the same sum, so the factor \(1/2\) is essential. The signed error \(e\) is the actual sum of orders at least four divided by \(A_n\), constant across all the pairs. Elimination gives \((Q\eta-1)a_n=G+\eta A_n\) and \((Q\eta-1)t_n=QG+A_n\). Subtraction verifies both margins.
* **59–65.** Every pair either has both indices at least five or exactly one low index. The possible dependence of an inner distribution on its outer slope is harmless. Fix all inner data at the actual values and enlarge the outer box with those data held fixed. The resulting margins are separately affine, and the interval test at each vertex encloses all the inner choices. Interpolating between ratio zero and \(\omega\) handles the true term at two even when its individual margin has the incorrect sign.
* **67–71.** Positive lower margin and negative upper margin imply \((U-L)a_n>0\). Only now is division by \(a_n\) justified. The last use of \(A_n=(Q-b_n)a_n\) closes the convolution bound.
* **[extend98.py](../computations/extend98.py), 13–58.** The unscaled §314 divisor is \(A(1-z^{n-1})(1-rz^{n+1})\). Its inputs and nonzero slopes are checked before use. The first power is prescribed, the switch exponentials are updated in ascending order and the normalization is applied last. The Taylor operations in [jets97.py](../computations/jets97.py) enclose the truncated high product, inverse residual, square root residual and affine-exponential remainder on the whole cell.
* **60–89.** The three ranges for \(Q_i=2+\chi+4z^i/(1-z^i)\) begin at 13, 5 and 12 for the distinct uses in the proof. In particular \(Q_{n-1}\) cannot be bounded with a box starting at 13. The code uses 12. The real interval weight includes uncertainty from the low jets. The checks include \(b_2>0\) and all inequalities needed before cubic division.
* **90–146.** The elementary symmetric coefficients are updated in descending order. Using the number of lower endpoints among the other \(m-1\) variables covers every permutation orbit. The two inner vertices per coordinate, both signed outer endpoints and the reflected cases are covered by symmetry. The minimum enclosure on the 30 cells exceeds .0037. I replayed [extend98.log](../computations/extend98.log), [first98.log](../computations/first98.log) and [cone97.log](../computations/cone97.log) exactly. With the same constants and cells of width .001 the last extension check at [.267,.268] gives a negative lower endpoint for a tested margin. This does not give a negative switch coefficient.

## 77. A single square root

* **Fold98, 1–19.** Multiplying the hat equation by \(\lambda\) gives \(hu=G\). At fixed \(h,u\), \(Y/Q=e^{-u}(\cosh b+uS(b))\). Subtracting the chord difference \(\lambda e^{-u}S(b)\) gives the displayed \(F\), including the negative sign in \(u-\lambda\).
* **21–23.** The geometric lower bound in §319 implies a finite radius \(R\) for \(a\). The bound on \(t/a\) is coefficientwise and gives radius at least \(R\) for \(t\). The formula for the chord gives analyticity of \(Y\) inside, since the inverse coefficient multipliers \(1/(1-rz^n)\) are bounded. The lower bound on its coefficients forces its radius down to \(R\). Section 293 excludes \(R\le w_*\). At real \(w\uparrow R\) both shifted inputs stay bounded. If \(h\to+\infty\) then \(u\to0\) and \(F/\cosh b\to1\), impossible. Thus every series converges absolutely on the boundary by monotone convergence and converges uniformly on the closed disk by the resulting summable majorant. Analyticity of \(a\) at \(R\) would extend its power series by the nonnegative interchange argument of §293.
* **27–32.** With equations ordered as \(hu-G,F-rY(zw)/Q\), the determinant is \(uF_u-hF_h\), the negative of the displayed expression. The zero set is unaffected. Direct expansion gives \(e^u(hF_h-uF_u)=(b^2+u(u-\lambda))S+(2u-\lambda)bS'\). Substitution gives exactly \(\alpha^2J\). A nonzero determinant at \(R\) would continue \(h,u\) by the implicit function theorem, contradicting the singularity.
* **34–45.** In the series for \(S'\), the coefficient at \(b^{2j+1}\) is that of \(bS\) divided by \(2j+3\). The weaker bound in the text follows by substitution of \(b=\alpha h\). The integral controls \(S^{(j)}(\alpha)\) from above by \(S(\alpha)\). The bracket in lines 41–43 is at most \(1/16+(3.4/16)/(2(1-3.4/16))<.20\). This uses the entire tail and avoids any false claim of monotonicity of adjacent derivatives of \(S\).
* **47–55.** The omitted terms have nonnegative coefficients of positive degree. The remaining linear and quadratic factors have lower bounds \(2-3/16-4.28/16=1.545\) and \(1-2.14(5.4)/16=.27775\). The use of \(a^3\preceq3.4a^2\) follows by multiplying the proven all-degree estimate by \(a\). At \(R\), \(S\ge S_0\) and \(-J_0\le3S_0\), whence \(a(R)<1.6\).
* **57–66.** The equality case for the absolutely convergent triangle bound actually needs only \(J_1>0\) in addition to weak signs. The second derivative-cost statement is one-sided. When \(v<0\) the term \(-2v(2+v)/h\) helps. For \(v\ge0\) its negative contribution is bounded by \(2(1/16)(2+1/16)<1/3\). The two remaining terms together cost at most \(8\alpha h\le h/2\) using \(\ell\le b\), \(0\le\ell'\le1\).
* **68–74.** The substitution \(u=G/h\) is local to \(H=h(R)>0\). It should not be used globally without a nonvanishing check on \(h\). Differentiating the normal form in the unknown coordinate gives \(\Phi_h=(h-H(w))(2E+(h-H(w))E_h)\). This second factor is locally nonzero. If the stationary value has an analytic square root the branch on the incoming real segment selects one analytic solution on an interval immediately left of \(R\), contradicting singularity. For odd order \(k\), \(|J|\asymp(R-w)^{k/2}\) contradicts the stated lower bound unless \(k=1\).
* **76.** At fixed \(G\), \(dt/dh=(2+v)/h>0\). For the chord difference the logarithmic derivative is \(\alpha((2+v)/h+\ell)>0\). This transfers the negative leading square-root coefficient from \(h\) to both other observables. The analytic part has matching derivatives from either side of the unit circle after scaling. The first remaining nonanalytic power is at least \(3/2\), with second angular derivative \(O(|\theta|^{-1/2})\). The Fourier remainder is therefore \(O(n^{-2})\) after scaling. The height mass for \(n>0\) is \(A w_*^n[-X]_n\), giving the ratio \(w_*/R<1\). Positivity in all degrees was already established, as required by §296.

## 79. Joint weak signs and the boundary of strict positivity

* **Front98, 1–17.** The width inequality from §319 suffices to repeat the common-radius argument. In this theorem \(J(R)=0\) and \([J]_1>0\) imply \(J_0<0\), no interior zeros and no other boundary zero. The factor \(e^{-u}\alpha^2/h\) is positive and bounded below near the real endpoint, giving the required one-sided bound on \(\Phi_h\).
* **19.** Boundedness of \(h'\) would give a finite limit by monotonicity. Hence \(q/\delta\) converges and Taylor expansion of \(\Phi=0\) gives \(\Phi_w(H,R)=0\). Every numerator term in the rescaled equation then has degree at least two in \(\delta\). Its derivative in \(y\) at the bounded solution is \(\Phi_h/\delta\), bounded away from zero. This really gives an analytic continuation of \(h\) and rules out bounded \(h'\).
* **23–27.** Monotonicity gives \(|q|/\delta\ge h'(R-\delta)\to\infty\). Since \(u'=G'/h-u h'/h\), a negative \(u(R)\) contradicts \(u'<0\). If \(u(R)=0\), the lower bound on \(u(R-\delta)\) forces the simple zero of \(G\). The expansion uses \(\delta^2=o(\delta|q|)\) and \(\delta q^2=o(\delta|q|)\). For the concave function \(U(\delta)=u(R-\delta)\) with \(U(0)=0\), \(U(\delta)/\delta\) must be at most its right limit \(g/H\). The positive correction contradicts this.
* **29–34.** The first inequality reduces to \((b/2)\sinh(2b)+b^2>\cosh(2b)-1\). The terms in \(b^2,b^4\) agree, and every later coefficient is strictly larger on the left. The estimate \(\ell'\le1/3\) follows by bounding the successive ratios of the even coefficients of \(\sinh^2 b\) by \(1/3\) and treating \(b^2\ge3\) directly. Differentiation verifies the third identity.
* **36–41.** With \(v=-s\) and \(0<s<2\), \(D=0\) gives \((h-s)^2<4\). The bound \(b\ell'<\ell\) gives the displayed strict lower estimate on \(hD_h/2\). Equivalently its right side is \((2-s)(2+2s-h\ell)\), positive since \(h<2+s\) and \(0\le\ell<1\). At \(v=0\) the factor is \(h=2\) and \(D_h=4-4\ell>0\).
* **43–49.** The second derivative is at fixed \(G\). In particular, differentiating \(-4\ell+2vh\alpha\ell'\) gives \(-8\alpha\ell'+2vh\alpha^2\ell''\). The lower bound simplifies to \(4/3+(8/3)v+(3/2)v^2>0\). As the prefactor relating \(\Phi_h\) and \(D\) is positive, \(D=D_h=0\) forces \(\Phi_{hhh}>0\).
* **53–64.** Writing \(A=\Phi_{hhh}/2>0\) and \(B=-\Phi_{hw}\), negativity of \(\Phi_h\) forces \(q^2=O(\delta)\) by absorbing the small-o term. The pure cubic \(q^3\) and the products \(q\delta,\delta^2\) are then \(o(\delta)\), forcing \(\Phi_w=0\). After dividing the equation by \(q\), the error \(\delta^2/q\) is \(o(\delta)\) by the already established unbounded slope. The resulting \(\Phi_h=(2A/3)q^2+o(\delta)\) is incompatible with \(\Phi_h\le-c\delta\), even if \(q^2=o(\delta)\). The ordinary fold follows by §332.
* **66–75.** The interior analytic extension uses the two-variable system, which remains regular even if \(h\) vanishes at complex arguments. For strict radial enlargement, fix a number \(m\) with \(|z|<m<1\) and take successive radius ratios between \(1\) and \(1/m\). The shifted disk then lies inside the preceding one, uniformly on a smaller parameter neighborhood by continuity. At the fold the stationary-value derivative in \(w\) is nonzero, so the singular radius is locally analytic. Rescaling puts the fold at one. Compact regular patches and a single analytic square-root chart give the uniform \(O(n^{-2})\) remainder as claimed. The price statements follow for each nearby fixed rate since the height signs for the finitely many early coefficients persist. This does not assert that every early center sign persists at a weak point.
* **77–85.** At a weak point all sufficiently late terms are strictly positive locally. Elsewhere a single negative coefficient persists. A finite subcover furnishes a cutoff, even when one of the weak signs is a tangential zero. A supremum over strict sign lists alone would be insufficient for this step. [first98.py](../computations/first98.py) tests the correct first derivative using \(t_1=k a_1\). The input cells have midpoint \((2i+1)/1024\) and radius \(1/1024\). Its tail follows from \(2/(48+1)<1/2\), and the multiplier normalization agrees with §309.

## A shorter purely analytic first-coefficient test

The computer check on 512 cells gives a stronger margin than needed. Here is an independent proof of positivity. Write \(k=1/c_1\), and distinguish the quantity \(K(x)=4/(1-rx)-2-\chi\) in §308. Put \(\ell=S'(\alpha)/S(\alpha)\). By the series used above, \(0<\ell\le\alpha/3<1/3\).

At \(\mu_*=(1+\chi)/(3-\chi)\), \(c(-\mu_*)=1\) and \(K(-\mu_*)=1+\chi(1-\chi)>1\) by the identity for \(r\) in §309. If \(\mu\le\mu_*\), then \(c_1\le1\), \(1<K(z)\le2\), and the linear relation
\[
 c_1=(K(z)-\ell)/(1-K(z)\ell)
\]
gives \(c_1>1\). Thus \(k<1\). The identity \(S''=S-2S'/\alpha\) now gives
\[
 \frac{[J]_1}{a_1S}
 =2+2\chi\alpha-2\chi k-\big((3-\chi^2)\alpha+2\chi+2k\big)\ell
 \ \ge\ 2+2\chi\alpha-2\chi-\frac{\alpha}3\big((3-\chi^2)\alpha+2\chi+2\big).
\]
The right side decreases in \(\chi\le1\) because its derivative is \(-2+4\alpha/3+2\chi\alpha^2/3<0\). Its value at one is \(2\alpha(1-\alpha)/3>0\).

## Constructive compact cutoff

The following working proof takes as input a closed interval with rational endpoints contained in \((0,\lambda_c)\). A certified finite coefficient reduction for the strict and weak **joint** tests can be found algorithmically by enumeration with strict inequalities. No uniform bound on the running time near \(\lambda_c\) is claimed.

### One interior disk

Use \(t_1=1\) and
\[
 E(h,u)=e^{-u}(\cosh(\alpha h)+uS(\alpha h)).
\]
The equations on the ordinary disk are
\[
 hu-\lambda+h(zw)(\lambda-u(zw))=0,\qquad
 F(h,u)-r E(h(zw),u(zw))=0.
\]
At a weak rate choose a rational radius \(d\) with \(\mu R<d<R\). A sup-norm ball of analytic pairs continuous on the closed disk and matching the first \(N\) jets is complete. Take its center to be the true degree-\(N\) Taylor polynomial, computed by §314. The residual vanishes through \(N\). Subtracting a polynomial matrix times the residual preserves the jets. If the matrix is \(M\), and \(A,B\) are the derivatives of the residual in its current and delayed pair respectively, check
\[
 \sup\|I-MA\|+\mu^{N+1}\sup\|MB\|<q<1
\]
on the ball, and center displacement strictly below \((1-q)\) times the ball radius. Indeed for any difference of pairs Schwarz's lemma supplies the factor \(\mu^{N+1}\). Check invertibility of \(M\) as well, or use the first bound at the fixed point. The unique solution matches the physical germ by triangular coefficient uniqueness with the prescribed first jet.

Existence of such certificates follows from uniform convergence of the jets on the disk and invertibility of \(A\) at the solution. Its inverse is analytic on a slightly larger disk by the absence of interior zeros of \(J\). Approximate that inverse uniformly by a polynomial, take a sufficiently small ball, and increase \(N\). All tests are strict so are valid on a small open interval of rates. The shifted inputs and their derivatives needed below are then computable to any precision by contraction iteration, with derivative errors bounded by Cauchy on an interior disk. Alternatively evaluate the convergent jets with geometric tails from the certified sup bound. For direct evaluations one must always leave positive clearance between the shifted argument and radius \(d\).

### Real fold and a single square-root domain

Put \(G(w)=\lambda-h(zw)(\lambda-u(zw))\) and \(K(w)=r E(h(zw),u(zw))\). Certify the real endpoint triple \(H,U,R\) by a finite-dimensional interval contraction for
\[
 HU=G(R),\qquad F(H,U)=K(R),\qquad J(H,U)=0 .
\]
The derivative is nonsingular because eliminating \(U\) locally gives the two equations \(\Phi=\Phi_h=0\) with \(\Phi_w\Phi_{hh}\ne0\). Require \(H>0\) and \(\mu R<d\). The fold candidate is identified with the desired germ by the matching test below.

Use the compact set
\[
 L=\{p:\Re p\ge0,\ |1-p^2|\le1\},\qquad w=R(1-p^2).
\]
Write \(h=H+pA,\ u=U+pB,\ f_1=hu-G(w),\ f_2=F(h,u)-K(w)\) and \(\nu=F_u(H,U)/H\). Solve
\[
 f_1/p=0,\qquad (f_2-\nu f_1)/p^2=0 .
\]
These two quotients are analytic at zero for independent \(A,B\). The constant terms vanish by the endpoint equations, and the full gradient of \(f_2-\nu f_1\) with respect to \(h,u\) vanishes there by \(J=0\). For evaluation near zero, use Taylor remainders rather than dividing interval enclosures containing zero. For example the first equation is \(HB+UA+pAB+pR\int_0^1G'(R-sRp^2)\,ds=0\). In the second equation the nonlinear term is the integral from zero to one of \(1-s\) times the Hessian of \(F-\nu hu\) at \((H,U)+sp(A,B)\) applied twice to \((A,B)\). The remaining term is \(R\int_0^1 (K'-\nu G')(R-sRp^2)\,ds\). The integrations can be bounded by subdivision and interval enclosures of the integrands. For the shifted path \(1-sp^2\) use convexity of the disk containing both endpoints.

The determinant in \(A,B\) is the original determinant divided by \(p\). At every weak point the solution extends analytically to a neighborhood of \(L\) by the ordinary local fold and regularity on the rest of the circle. There are no zeros of this new determinant on \(L\), including zero by the nonzero coefficient of the square root in \(J\). Take a small closed thickening of \(L\), maintaining \(\mu|w|<d\) and regularity. One contraction with rational-function proposals for the pair \(A,B\) and the inverse matrix suffices in uniform norm on this thickening. To see why proposals exist, take a polygonal region containing the thickening strictly inside the common analytic neighborhood. Cauchy's formula on its oriented boundary, including holes if any, approximated by Riemann sums and then rational complex coefficients, gives such rational functions with poles away from the thickening. All derivative and residual bounds are computable by interval subdivision on finite unions of rational squares enclosing the thickening. Use strict inequalities and choose a smaller rational thickness if necessary. The contractive ball test can be made pointwise in \(p\), so its uniform limit is analytic on the interior. At \(p=1\) require that the true stationary values, transformed into \(A,B\), are strictly inside the pointwise ball. They satisfy the equations at \(w=0\), and pointwise uniqueness identifies the branch with the ordinary germ by the implicit function theorem there. Real coefficients follow by uniqueness, taking a conjugation-symmetric domain and proposals.

### A direct tail bound by integration along a slit

For each of the two observables in the joint test certify \(|f(p)|\le M\) on a closed \(\rho\)-thickening of \(L\) and \(f'(0)\le-b<0\), with \(b,M,\rho\) rational and positive. The derivative test is feasible at a weak point by the simple fold. Choose a rational
\[
 0<\delta<\min\{\rho^2/2,\ b\rho^3/(4M),\ 1\}.
\]
On \(|x|\le1+\delta\) slit from 1 along the positive axis, \(p=\sqrt{1-x}\) remains in the thickening. Indeed for \(|x|>1\), compare with the root at \(x/|x|\), taking compatible boundary values. Both square roots lie in the same closed quadrant, so their squared distance is bounded by \(|x-x/|x||\).

The jump on the two lips at \(x=1+v\), \(0<v<\delta\), is \(f(-i\sqrt v)-f(i\sqrt v)\), with imaginary part at least \(b\sqrt v\). Its leading term contributes at least \(2b\sqrt v\), and by Cauchy the odd terms from degree three on cost at most \(4Mv^{3/2}/\rho^3\). Deforming the coefficient circle onto the slit and the outer circle gives for integers \(n\ge1/\delta\)
\[
 [x^n] f(\sqrt{1-x})\ \ge\
 \frac b{2\pi}\int_0^{1/n}\frac{\sqrt v}{(1+v)^{n+1}}\,dv
 -M(1+\delta)^{-n}
 \ \ge\ \frac b{12\pi n^{3/2}}-M(1+\delta)^{-n}.
\]
The small inner circle at the branch point contributes zero in the limit since \(f\) is bounded, and \((1+1/n)^{n+1}\le4\). For an integer \(N\ge3/\delta\), the rational inequality \(48MN^2<b(1+\delta)^N\) suffices for all \(n\ge N\), since \((1+1/n)^2<1+\delta\) thereafter.

Every rate with a negative coefficient admits a strict finite negative witness on a neighborhood by jet arithmetic. Every joint weak rate admits the verified uniform tail on a neighborhood by the argument above. Enumerate rational rate cells with either type of certificate and dovetail the searches for strict inequalities. A finite rational cover of the compact input interval must eventually appear. Taking the maximum of its negative witness indices and its tail cutoffs yields the desired reduction. A negative witness is sufficient on its cell even if no asymptotic singularity there is known. This conclusion addresses joint signs, not the center test in isolation.

## Handling equality in the finite test

A compact cutoff still leaves finitely many coefficient signs on a continuous interval. Plain interval subdivision can fail to terminate at a tangential zero. The following exact sign method handles that issue, including at a first loss of strict positivity.

Set \(X=\lambda\) and \(Y=e^{X/4}\) in this paragraph. Then \(r=Y^{-4}\), \(s=Y^{-2}\) and \(\chi=(Y^2-1)/(Y^2+1)\). All stationary data except the multiplier in §313 are rational functions over \(\mathbb Q(X,Y)\). Write \(\beta^2-4r=C/Q^2\), clearing denominators to polynomials with \(Q>0\), \(C>0\) throughout the input interval on the curve. Use the unscaled recurrence of §314 with the normalization there. This rescaling of the argument is by a positive factor, preserving signs. For \(n\ge2\) the factor \((1-z^{n-1})(1-rz^{n+1})\) is strictly positive. The stationary slopes are nonzero. Thus the entries can all be computed using additions, products and divisions with nonzero denominators, beginning with the positive square root of \(C\). For \(J\), compute \(\cosh b,\sinh b\) by differentiation as in §341, since the initial exponentials are \(Y^{\pm1}\). The only extra divisions are by positive constants or by \(h\) with constant term one.

Store each expression as \((A+B\sqrt C)/(D+E\sqrt C)\) with polynomial entries. Multiply using \((\sqrt C)^2=C\), and perform division by interchanging numerator and denominator of the divisor. Avoid rationalizing denominators, since the algebraic conjugate might vanish even where the physical denominator does not. The sign of \(A+B\sqrt C\) follows from the signs of \(A,B,A^2-CB^2\) by comparing magnitudes when the summands have opposite signs. The same holds for the denominator.

Factor the finite list of nonzero polynomials over \(\mathbb Q\), retaining signs and multiplicities, and drop any powers of the positive \(Y\). For an irreducible factor \(P\) remaining let
\[
 \mathcal D=\partial_X+\tfrac14Y\partial_Y .
\]
Then \(P\) and \(\mathcal DP\) are coprime. Indeed \(\mathcal DP=cP\) for a constant \(c\) is the only divisibility possibility by total degree. Comparing a nonzero coefficient \(p_j(X)\) of \(Y^j\) gives \(p_j'=(c-j/4)p_j\), requiring \(p_j\) constant and \(c=j/4\). This forces a monomial in \(Y\), already removed. Distinct nonassociate factors are also coprime.

Two coprime rational bivariate polynomials have only algebraic common points, by elimination in each variable. If both use only the same single coordinate their coprimality gives no common point. The [Hermite–Lindemann theorem in Michel Waldschmidt, *Introduction to Diophantine methods, irrationality and transcendence*, Theorem 2.1, p. 45](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/IntroductionDiophantineMethods.pdf#page=45) excludes an algebraic point on the curve with \(X>0\), since then a nonzero algebraic \(X/4\) would have algebraic exponential. It follows that each retained factor has only simple real zeros on the curve and two distinct factors never vanish at the same rate. The original coefficients can still have multiple zeros because multiplicities are restored.

At a positive rational endpoint \(a\), a factor vanishes exactly when \(P(a,Y)\) is the zero polynomial, by the same theorem. In every other case interval evaluation to increasing precision determines the sign. Enumerate finite rational subdivisions in which each cell either excludes zeros by interval evaluation of all factors or singles out one factor, with the others bounded away from zero and its derivative bounded away from zero throughout the cell. Such subdivisions exist by compactness, simple roots and the absence of shared roots. Compare endpoint signs to decide a root in each monotone cell, counting shared endpoints only once. This isolates every root with arbitrarily refinable rational brackets and specifies the signs at and between the roots. Restoring multiplicities, radical comparisons and denominator signs gives an exact finite decision and an ordered description of the joint sign sets on the compact interval.

The procedure does not claim polynomial complexity, a uniform cutoff up to \(\lambda_c\), or a decision for a point supplied only by an arbitrary approximation oracle with no way to decide equality. The analytic certificate and finite exact sign method are mathematical constructions. I have not run the resulting general search on a large new interval.

## A stronger unconditional interval by regrouping triples

**Proposition.** On \(1/4\le\lambda\le4/5\), every positive-degree coefficient of \(a,t,J\) is strictly positive. In particular, combining §§327–331, 337–340 with this calculation gives all joint signs and the consequent one-square-root and sharp calibration conclusions through \(4/5\). The covering interval includes its endpoints. This argument uses a finite interval-arithmetic certificate and gives no all-rate claim.

**Recurrences.** Keep the notation of §§308–309, 327–329. Write \(a_i=[w^i]a,\ t_i=[w^i]t,\ b_i=t_i/a_i,\ D_i=[w^i]a^2,\ A_i=[w^i]at\), with \(a_1=1\). With \(S(x)=\sinh(x)/x,\ \alpha=\lambda/4,\ \chi=\tanh\alpha\) put
\[
 Q_i=2+\chi+\frac{4z^i}{1-z^i},\quad
 k_i=2-\chi+\frac{4r z^i}{1-r z^i},\quad
 g_i=S(\alpha)-k_iS'(\alpha),\quad
 \eta_i=(k_iS(\alpha)-S'(\alpha))/g_i .
\]
Use \(Q_i a_i=t_i+A_i,\ \eta_i t_i=a_i+G_i\). As in §328, the contribution of order \(m\ge2\) to \(G_i\) is the sum over ordered positive compositions \(s_1+\cdots+s_m=i\) of \(\prod a_{s_j}\) times
\[
 d_{m,i}(x)=\frac{\alpha^{m-2}}{m!g_i}
 \sum_{j=0}^m e_j(x)
 \{\cosh^{(m-j)}(\alpha)-(j+\alpha k_i)S^{(m-j)}(\alpha)\},
 \qquad x_j=b_{s_j}.
\]
Write \(E_{h,i}\) for the contribution of all orders \(m\ge h\) divided by \(A_i\) when \(i\ge2\). At each step \(A_i\) depends only on lower degrees.

**Induction.** Use \(L=.5,\ U=.96,\ M=3.5,\ N=16\). Prove strict positivity, \(L<b_i<U\) for \(i\ge3\), and \(D_i\le M a_i\) at all degrees. The program [triple99.py](../computations/triple99.py) uses [extend98.py](../computations/extend98.py) with these revised constants through degree \(N\), testing the base, \(L<b_1<1\) and \(0<b_2<L\). It uses 55 closed cells of length \(1/100\) and the Taylor arithmetic of [jets97.py](../computations/jets97.py). In what follows let \(n\ge17\) and assume all lower degrees.

As in §327 the code checks
\[
 (b_1-L)(b_1+L)>a_2(\overline Q_{16}-L)(L-b_2)
\]
where the bar gives an upper bound over all indices at least 16 via \(|z^i|\le\mu^{16}\). Since \(A_{n-1}\ge (b_1+L)a_{n-2}\) and \(A_{n-1}=(Q_{n-1}-b_{n-1})a_{n-1}\), the term of index 1 pays for the term of index 2 in \(\sum_{i+j=n}a_i a_j(b_i-L)\), which thus gives \(A_n\ge L D_n\). Use this bound also for earlier indices at least 17. The program checks \(Q_i>U,\ (Q_i-L)/L<M,\ Q_i\eta_i>1,\ g_i,k_i>0\) for \(i\ge17\) by \(|z^i|\le\mu^{17}\).

**Two remainders.** For \(17\le i\le n\) use
\[
 E_{h,i}\in\mathcal E_h=
 \sum_{m=h}^{8}\frac{M^{m-2}}{L}\operatorname{hull}(0,I_m)
 +[-1,1]\frac{(\alpha M)^7 2^9 e^\alpha(10+\alpha k)}
 {9!\,g L(1-22\alpha M/100)},\qquad h=3,4.
\]
Here \(k,g\) range over the enclosures for high indices and \(I_m\) is the vertex range of \(d_{m,i}\) on \([L,U]\times [b_2,\max(b_1,U)]^{m-1}\) with outward bounds. One part has size at least 3 since \(i>2m\) when \(m\le8\). Permutation symmetry and separate affinity justify the vertices. The induction gives \([w^i]a^m\le M^{m-2}D_i\) by contracting at smaller degrees, leaving at least one other factor at each contraction. For \(m\ge9\) use \(\sum e_j(x)\le 2^m\) and derivative bounds \(e^\alpha\), with ratio of consecutive majorants at most \(2\alpha M(11/10)/10\). For \(S^{(j)}(\alpha)\), \(j\le8\), truncate the series in §328 just before exponent 38. The omitted tail is bounded by \(2/(4^{38}38!)\) since \(\alpha\le1/5<1/4\).

For \(4\le i\le16\) compute the inner remainder exactly up to enclosure via
\[
 E_{3,i}=
 \frac{a_i(\eta_i b_i-1)-\sum_{p+q=i}a_p a_q d_{2,i}(b_p,b_q)}{A_i}.
\]
Here the program checks \(g_i>0,\ Q_i\eta_i>1,\ A_i>0\) separately.

**Splitting the quadratic.** For \(p+q=i\ge4\), \(x=b_p,\ y=b_q,\ W=(x+y)/2\) define
\[
 C=d_{2,i}(x,y)+E_{3,i}W,\quad
 H_{pq}=\frac{\eta_i W+C}{Q_i\eta_i-1},\quad
 T_{pq}=\frac{W+Q_i C}{Q_i\eta_i-1}.
\]
For \(i=2,3\) use \(H_{pq}=a_i/D_i,\ T_{pq}=t_i/D_i\) directly. Then
\[
 (a_i,t_i)=\sum_{p+q=i}a_p a_q(H_{pq},T_{pq}).
\]
Indeed, the weighted sums of \(W,C\) are \(A_i,G_i\) for \(i\ge4\), and solving the two linear equations gives the displayed identity. This is an identity after summation. The individual \(H_{pq}\) need no lower bound, and there is no division by these factors.

For the outer index \(n\) set \(Q=Q_n,\ \eta=\eta_n,\ B=L,U\), with sign \(\sigma=+1,-1\), respectively. Write
\[
 P_B(x,y)=(Q-B)(d_{2,n}(x,y)+E_{4,n}(x+y)/2)+(1-B\eta)(x+y)/2
 =c_0+c_1(x+y)+c_2xy .
\]
Eliminating \(a_n,t_n\) as in §329 gives
\[
 (Q\eta-1)(t_n-Ba_n)
 =\sum_{i+j=n}a_i a_j P_B(b_i,b_j)
 +(Q-B)\sum_{p+q+j=n}a_p a_q a_j d_{3,n}(b_p,b_q,b_j).
\]
In the first sum delete \(i=1\) and double its reflection \(j=1\). As \(n>2\) they are distinct. Split each remaining \(i=p+q\) by the preceding identity, using \(a_i b_i=t_i\). The multiplier of \(a_p a_q a_j\) becomes
\[
 V(p,q;j)=(1+\mathbf1_{j=1})
 \{H_{pq}(c_0+c_1 b_j)+T_{pq}(c_1+c_2 b_j)\}.
\]
Finally average over the three cyclic placements of the outer part. Each permutation bijects the set of ordered triples, so repeated indices need no special multiplicity correction. It suffices to check
\[
 \sigma\left\{\frac{V(p,q;j)+V(p,j;q)+V(q,j;p)}{3}
 +(Q-B)d_{3,n}(b_p,b_q,b_j)\right\}>0.
\]
In this grouping a loss on one placement may be recovered from the other two placements of exactly the same triple.

**Coverage of tests.** Hold the sizes and all remainder choices fixed first. Each signed expression is separately affine in the three slope slots, in \(E_{4,n}\) and in the inner remainder slots considered separately. Even equal indices can be given independent slots. Thus for size 1 or 2 use the corresponding Taylor enclosure, and for all sizes at least 3 use the two vertices \(L,U\). At least one size is at least 3. The program iterates over the resulting unordered triples, with the three placements restored in the formula. For a placement with both inner sizes below 3 their sum is exact. Otherwise its sum is at least the sum of the two class minima, and at least \(17-j\) when the outer size \(j\) equals 1 or 2. Allow every such size through 16 plus the entire class of sizes at least 17, using the endpoints of \(\mathcal E_3\) for that class. Use the two endpoints of \(\mathcal E_4\) outside. At each vertex the program takes the smallest signed lower bound independently in each placement. This only enlarges the admissible choices. Separate affinity is applied before taking these minima. The transcript [triple99.log](../computations/triple99.log) gives a lower bound greater than .02430 for both signed tests across all 55 cells. The code requires more than .01.

Consequently \(La_n<t_n<Ua_n\) forces \(a_n,t_n>0\) and \(D_n\le A_n/L=(Q_n-b_n)a_n/L<M a_n\), closing the induction.

**Jacobian.** The ratio of the coefficient of \(b^{2j+1}\) in \(S'(b)\) to that in \(bS(b)\) is \(1/(2j+3)\), so \(S'(b)\preceq bS(b)/3\) after substitution of \(b=\alpha h,\ h=1+a\). In §331 use \(M=3.5,\ \alpha M\le.7\) and
\[
 \alpha+\sum_{j\ge2}(\alpha M)^{j-1}/j!
 \le .2+\frac{.7}{2(1-.7/3)}<1
\]
to obtain \(S-S_0\preceq\alpha S_0 a\). Since \(t\preceq a,\ \chi\le\alpha,\ ah^2\preceq a+(2+M)a^2\), the positive-degree Jacobian satisfies
\[
 J-J_0\succeq S\{(2-3\alpha)a+a^2-2a(\chi+\alpha h^2/3)\}
 \succeq S(.86a+.26a^2).
\]
Every positive-degree coefficient is therefore strictly positive, as required.

## Continuing the interval through the tie

**Proposition.** Every positive-degree coefficient of \(a,t,J\) is strictly positive also on \(4/5\le\lambda\le29/25\). Together with the arguments above and §§327–331 this gives strict joint signs for \(0<\lambda\le29/25\) with the consequences of Theorems 77 and 79. The explicit constant in Theorem 73 still comes from its own proof.

**Stronger induction.** Keep the preceding notation with \(L=.47,\ U=.98,\ M=3.9,\ N=16\). Require \(D_i\le M a_i\) except \(D_2\le4.4a_2\). In addition prove
\[
 E_-=-.115<E_{3,i}<E_+=.36\qquad(i\ge17).
\]
The revised [tiecone99.py](../computations/tiecone99.py) checks the same base, lag-two compensation, denominator signs and \(Q_i\) bounds as above with the new constants and exception. For \(4\le i\le16\) use the actual \(E_{3,i}\) enclosed from the finite coefficients.

The exception at degree 2 does not increase the contraction bound for products of three or more factors. Indeed \(a_{i-1}\le D_i\le4.4a_i\) for \(i\ge2\), so \([a^k]_{s-1}\le4.4[a^k]_s\) for \(k\ge1\) by shifting the first part up by one. Now \(a^2-Ma\) has coefficient \(-M\) at 1, coefficient \(1-Ma_2\le1-M/4.4\) at 2, and nonpositive coefficients thereafter. Multiplying by \(a^{m-2}\) for \(m\ge3\) gives \([a^m]_n\le M[a^{m-1}]_n\), since \(4.4-M=.5<M\). Only earlier degrees enter the product bound and the shift at \(s=n-1\).

**Outer remainder.** Normalize the terms of order four and above in \(G_n\) by \([a^3]_n\), writing the quotient as \(e\). This differs from \(E_{4,n}\) above. The program uses the range
\[
 \sum_{m=4}^{14} M^{m-3}\operatorname{hull}(0,I_m)
 +[-1,1]\frac{(\alpha M)^{12}2^{15}e^\alpha(16+\alpha k)}
 {g\,15!(1-22\alpha M/100)} .
\]
Use the full cube \([b_2,\max(b_1,U)]^m\) for \(I_m\), with outward endpoints. The contraction gives the powers of \(M\). At 15 the first bound drops a factor \(\alpha<1\), and the successive ratios from 15 are at most \(2\alpha M(17/16)/16<22\alpha M/100\). For the \(S\) derivatives through order 14 the omitted tail is bounded by \(2/(3^{38}38!)\) since \(\alpha\le.29<1/3\).

**Four weighted tests.** Use \(W=(x+y)/2\) and \(P(x,y)=c_0+c_1(x+y)+c_2xy\).

| \(B\) | \(\sigma\) | \(P\) | \(f\) |
|---|---|---|---|
| \(L,U\) | \(+1,-1\) respectively | \((Q-B)d_{2,n}(x,y)+(1-B\eta)W\) | \(Q-B\) |
| \(E_-,E_+\) | \(+1,-1\) respectively | \(-B W\) | \(1\) |

The desired positive quantities are the signed sums
\[
 \sigma\left(\sum_{i+j=n}a_i a_j P(b_i,b_j)
 + f\sum_{p+q+j=n}a_p a_q a_j(d_{3,n}(b_p,b_q,b_j)+e)\right).
\]
The first two equal \(\sigma(Q\eta-1)(t_n-Ba_n)\). The last two are \(\sigma A_n(E_{3,n}-B)\). In particular the current remainder \(E_{3,n}\) is tested from lower terms and is never assumed in its own proof.

Choose constants for the four rows as follows. All entries after the first column are in thousandths. The vector entries correspond to \(j=1,\ j=2,\ b_j=L,\ b_j=U\), with affine interpolation in \(b_j\) for \(j\ge3\).

| \(B\) | \(r_2\) | \(\theta\) | \(\nu\) |
|---|---|---|---|
| \(L\) | 845 | 0,175,0,0 | 1040,0,0,0 |
| \(U\) | 1510 | 700,0,0,354 | 0,0,0,0 |
| \(E_-\) | 0 | 0,0,0,50 | 0,0,0,0 |
| \(E_+\) | 1170 | 0,0,0,0 | 0,7,93,181 |

In the quadratic sum use multiplier \(w_{ij}=0\) for \(i=1\), \(2\) for \(j=1\), \(r_2\) for \(j=2\), \(2-r_2\) for \(i=2\), and \(1\) elsewhere. The cases are disjoint because \(n\ge17\). The identity \(w_{ij}+w_{ji}=2\) preserves the sum. Use the earlier formulas for \(H_{pq},T_{pq}\) with \(i=p+q\). Replace each signed placement by
\[
 Z(p,q;j)=\sigma w_{ij}
 \{H_{pq}(c_0+c_1b_j)+T_{pq}(c_1+c_2b_j)\}
 +\mathbf1_{i\ge17}\{\theta_j(LH_{pq}-T_{pq})+\nu_j(T_{pq}-UH_{pq})\}.
\]
The added terms have nonpositive **sum**. For fixed \(i,j\), use the interpolated multipliers at the actual outer slope. Summing against \(a_p a_q\) gives \(\theta_j(La_i-t_i)+\nu_j(t_i-Ua_i)\le0\) when \(i\ge17\), by nonnegative multipliers and the induction at \(i<n\). Individual placements may have either sign. These multipliers were selected by numerical exploration. Their verification uses only the displayed rational constants.

It suffices that
\[
 \tfrac13\{Z(p,q;j)+Z(p,j;q)+Z(q,j;p)\}
 +\sigma f(d_{3,n}(b_p,b_q,b_j)+e)>0
\]
on every triple. The same independent-slot vertex argument applies because the added terms are separately affine and \(E_{3,i}\) for \(i\ge17\) ranges over the induction interval with \(i<n\). The outer remainder is evaluated directly by its interval. The [transcript](../computations/tiecone99.log) covers 90 closed cells of width \(1/250\). The four signed lower bounds exceed .04580, .00295, .00142 and .01250 respectively, and the program requires each to exceed .001. This proves the new remainder bounds along with both slope bounds. The same lag compensation and \(D_n\le (Q_n-L)a_n/L<M a_n\) close the induction.

**Jacobian.** Retain \(S'(b)\preceq bS/3\) and use \(S^{(j)}(\alpha)\le \cosh(.29)/3<.35S_0\) for \(j\ge2\) by integration of \(x^j\) on \([0,1]\). Since \(a^j\preceq 4.4 M^{j-2}a\) for \(j\ge2\), the series with ratios at most \(\alpha M/3\) gives
\[
 S-S_0\preceq S_0 a\left(\frac{\alpha^2}{3}
 +\frac{.35(4.4)\alpha^2}{2(1-\alpha M/3)}\right)
 \preceq .14 S_0 a.
\]
Hence \(t\preceq a,\ ah^2\preceq a+5.9a^2,\ \alpha\le.29\) give
\[
 J-J_0\succeq S\{(2-.42)a+a^2-2a(\chi+\alpha h^2/3)\}
 \succeq S(.80a-.141a^2)\succeq .17S a,
\]
where the last step uses \(a^2\preceq4.4a\). This proves the Jacobian signs too.
