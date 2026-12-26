# Theorems 63 and 64, and a proof at every sufficiently small rate

Review of [Generic96](../paper/Generic96.tex) and [Segment96](../paper/Segment96.tex). Line numbers include blank lines. I found no counterexample to either theorem at the stated fixed rates. The first part is a new argument for a continuum of rates all the way down to zero. It supplies a stronger coefficient bound than the density-one condition. It does not yet reach onset.

## I. Strict signs and an exponential lower bound for every \(0<\lambda\le 1/100\)

Use exactly \(X,U,V,Q\) of §260, \(z=-\mu\), \(r=e^{-\lambda}\), \(\alpha=\lambda/4\), \(\chi=\tanh\alpha\), \(S(v)=\sinh(v)/v\). The normalization of the first derivative need only satisfy \(X_1<0\). Here subscripts on germs denote Taylor coefficients. For this proof put
\[
 C=(U+V)/2,\quad C_0=(2+\chi)/4,\quad
 a=2(V-U)-1,\quad t=4(C_0-C),\quad b=\alpha(1+a).
\]
Both \(a,t\) have zero constant term. I claim that for every \(n\ge1\)
\[
 a_n,t_n>0,\qquad .925\le a_n/t_n\le2.6,\qquad
 [a^2]_n\le7a_n.
 \tag{1}
\]
Consequently \(-X_n\ge e^{-C_\lambda n}\) for every \(n\ge1\).

### Exact equations

Write \(Y=1-X,\ B=Y-rY(zw)\) and \(x=z^n\). The chord through the two switches has
\[
 B=\lambda Qe^{-\lambda C}S(b)
   =(1-r)e^{\alpha t}S(b)/S(\alpha),\qquad
 Y=BC+Qe^{-\lambda C}\cosh b.
\]
Indeed at either switch \(T\), \(Y-BT=Qe^{-\lambda T}\). Subtract and average. The hat row says
\((1+a)C + ((1+a)(1-C))(zw)=1\).
Thus, with
\[
 c=\frac{1-x}{2(1+x)+\chi(1-x)},\qquad k=\frac4{1-rx}-2-\chi,
\]
the two coefficient equations for \(n\ge1\) are
\[
 a_n=c(t_n+[at]_n),\qquad
 [e^{\alpha t}(\cosh b-\alpha(k+t)S(b))]_n=0.
 \tag{2}
\]
For the second use \(Y_n=B_n/(1-rx)\), **after** computing each coefficient. The number \(k\) is held fixed when extracting the displayed degree. At degree one, \(B_1>0\) and the first equation give \(t_1>0,\ a_1=c t_1\).

### Constants

The multiplier satisfies \(\beta\mu-r\mu^2=1\). Substituting the stationary switch derivatives of §74 into §197 gives, with \(s=e^{-\lambda/2}\) and \(J=S(\lambda/2)\),
\[
 \beta=\frac{(1+r)(2J-1)+8sJ}{2J+1}.
\]
Since \(1\le J\le1.000005,\ .995\le s\le1,\ .99\le r\le1\), we have \(3.316<\beta<3.334\) and \(.332<\mu<.336\) by substitution into the increasing quadratic on \([0,1]\). It follows that
\[
\begin{array}{c|c}
 n & c\\ \hline
 1 & [.994,1.007]\\
 2 & [.398,.401]\\
 \ge3 &[.486,.540].
\end{array}
\]
For the last line use \(-.336^3\le x\le .336^4\). For \(n\ge2\), \(1.85< k<2.51\). All \(S\) and its derivatives below are evaluated at \(\alpha\). Let \(g=S-kS'\), \(\eta=(kS-S')/g\). Then
\[
 .9978<g<1.00001,\qquad -.011<\eta-1/c<.007.
\]
Indeed \(1\le S<1.000002,\ 0<S'<.00084,\ 1/3\le S''<.334,\ 0<S'''<.00251\) by the series or \(S(v)=\int_0^1\cosh(vu)\,du\). Now use
\[
 \eta=k+(k^2-1)S'/g,\qquad
 k-1/c=-2\chi-\frac{4(1-r)x}{(1-rx)(1-x)} .
\]

### Controlling all nonlinear terms, including the long tail

Assume (1) through \(n-1\). Write \(A=[at]_n>0\). Divide the second equation in (2) by \(\alpha^2g\), using \(\cosh\alpha-S=\alpha S'\). It becomes
\[
 a_n-\eta t_n + H A=0 .
\]
Precisely, \(g H A\) is the degree-\(n\) coefficient of the sum of
\[
 \sum_{j+\ell=m}\frac{\alpha^{m-2}a^j t^\ell}{j!\ell!}
 \big(\cosh^{(j)}\alpha-(\ell+\alpha k)S^{(j)}(\alpha)\big)
 \qquad (m\ge2).
\]
The principal comparison is
\[
 h=\frac{[a^2-t^2]_n}{2A},\qquad
 \frac{.925-1/.925}{2}\le h\le\frac{2.6-1/2.6}{2}.
\]
The bounds follow by multiplying the coefficientwise cone by \(a\) or \(t\) and summing. Here \([a^2]_n/A\le2.6,\ [t^2]_n/A\le1.082\).

* For \(m=2\), the three parenthesized factors in descending \(j\) differ from \(1,0,-1\) by at most \(.00211,.00251,.0064\), respectively. The middle one is positive because \(\sinh\alpha=\alpha S\) and \(S'\le\alpha\cosh(\alpha)/3\). The total difference after division by \(A\) is below \(.0088\).
* For \(m=3\), absolute bounds in descending \(j\) are \(.003,.67,.004,2.01\). By induction \([a^2 t]_n\le7A\), since the factor \(t\) has positive order. Thus \([a^3]_n,[at^2]_n,[t^3]_n\) are bounded by \(7A\) times \(2.6,1.082,1.082^2\), respectively. The contribution divided by \(A\) is below \(.013\).
* For \(m\ge4\), \([a^m]_n\le 7^{m-2}[a^2]_n\) by successively contracting a pair while at least one other factor remains. Every \(t\) may be bounded by \(1.082a\) in the products. Since all derivatives of \(S,\cosh\) are at most \(e^\alpha<1.003\) in modulus here, the tail divided by \(A\) is at most
\[
 2.6(1.003)\sum_{m\ge4}\frac{(.0175)^{m-2}(2.082)^m(m+1.007)}{m!}<.0032.
\]
The successive ratios are below .009.

Consequently \(|H-h|<.029\), including division by \(g\). In the lower estimate use the unrounded \((.925-1/.925)/2>-.07805\) with the sharper bound
\[
 |H-h|\le (.0088+.013+.0032+.0022(1.108))/.9978 < .0276 .
\]
In particular \(-.107<H<1.15\). At \(n=2\) only the quadratic terms contribute. The positive mixed term and \(a_1/t_1\ge.994\) give \(H\ge(.9978\cdot.994-1.0064/.994)/(2\cdot.9978)>-.011\).

### Closing the induction

The equations give
\[
 t_n=\frac{c+H}{\eta-c} A>0,\qquad
 \frac{a_n}{t_n}=\frac{1+c(\eta-1/c+H)}{c+H}.
\]
The ratio decreases with \(H\) because \(\eta>c\). Insert \(H=1.15,\ \eta-1/c=-.011\) for a lower bound, minimized at \(c=.398\), giving above .938. For the upper bound insert \(\eta-1/c=.007\) and \((H,c)=(-.011,.398)\) at degree two or \((-.107,.486)\) thereafter. Both give less than 2.6, by monotonicity in \(c\) after the substitutions. Also \(a_n\ge c A\ge(.398/2.6)[a^2]_n>[a^2]_n/7\). This proves (1).

Finally \(a_n\ge a_1(a_1/7)^{n-1}\) by retaining the first summand of the square. Since \(S\) has positive derivatives at \(\alpha\),
\[
 -X_n=\frac{1-r}{(1-rx)S(\alpha)}[e^{\alpha t}S(b)]_n
 \ge\frac{1-r}{1+r}\frac{\alpha a_n}{2.6}.
\]
This gives the exponential lower bound after adjusting a rate-dependent constant. The change from the coefficients of \(X\) to \(\gamma_n\) in §260 only changes this constant.

Theorem 64 now gives the positive moment representation from the initial coordinate for **each** rate in this interval. In §§290–291 take \(m=\lceil C_0\sqrt d\rceil\) since the logarithmic loss on the first \(d\) coefficients is only \(O_\lambda(d)\). The same proof yields Theorem 63 with no excluded rates here and remainder \(O_\lambda(d^{3/2}+\sqrt{dN})\). This argument gives no ratio asymptotic for successive masses. It does not prove Theorem 65 on the enlarged set.



## II. Theorem 63 line audit

* **Generic96 lines 1–15.** The quantifier is for a fixed rate. For the quoted error divide by \(dN\), bounding the two terms by \(\sqrt{\log(N+2)/N}\) and \(1/\sqrt N\) respectively. At \(B=0\) the linear difference between the triangular numbers and the displayed quadratic terms is absorbed. The references to every split include bounded \(d\). This distinction matters in attempts to remove the exceptional set.
* **17–20.** In §241 the centered signed row has zero constant term simultaneously at all parameter values. On a complex neighborhood of each *real* center the two scalar switch equations have simple roots, and the row integral can be written explicitly by those roots. No complex sign operation is used. Uniform convergence of the row series on a smaller polydisk yields a holomorphic map on \(c_0\). Invertibility on the unknown coordinates persists by the Neumann series on a sufficiently small neighborhood. The scalar multiplier root is holomorphic there, separated from zero and the other root. Take \(\sup|z|<\vartheta<\sqrt{\inf|z|}\) after shrinking. The resulting Koenigs iterates and inverse are holomorphic jointly in the parameter and scalar input. A finite cover gives a common input radius. Coefficients agree by the same linearized equations on overlaps, or by the identity theorem using disks centered on the real interval. Cauchy's estimate gives the exponential majorant. At the tie, \(X=\phi(-Aa_*w)/A\) and the strict low-order and all-tail bounds of §263 give the claimed lower bound after rescaling. Part I supplies another anchor if the chosen compact interval is enlarged accordingly.
* **22–26.** A thin convex neighborhood of the compact interval suffices. Its inverse image under a disk map is compact when restricted to the interval, so \(r_1<1\) exists. Dividing the bounded function by a finite Blaschke product preserves the bound. One may apply the maximum modulus principle on concentric disks tending to the unit disk, using uniform boundary modulus convergence of the finite product. At zero the quotient has modulus at least \(|g_n(0)|\), and the product has modulus at most \(r_2^k\). This yields both the zero count and the Harnack bound. Multiplicities are essential in the count.
* **28–32.** The denominator of each Blaschke factor has modulus at most two. Thus away from the disks the logarithmic loss from the product is at most \(O_p(n\log(n+2))\). For each \(p\) the sum of the \(t\)-powers of diameters is finite for \(pt>2\), even if some disks coincide. The exceptional operation is intersection over \(p\), because one working exponent suffices. The finitely many exceptional *indices* at the chosen rate can be absorbed only after also excluding all actual zeros. Taking the countable union over compact intervals is then safe.
* **34–40.** Section 147 excludes finite contact with the stationary height. The late coordinate \(v_J\) is nonzero and may be arbitrarily small. Hence the coefficients satisfy a geometric upper bound while \(\log|v_J|^n\) costs only \(O_\lambda(n)\) in the lower bound. In particular \(J\) is independent of \(B,d,D\).
* **42–49.** For the basis at \(a_j\) the modulus exponent of the denominator is \(T_j+j(k-j)=T_k-T_{k-j}\). Remaining product factors are bounded away from zero by \(\prod_{\ell\ge1}(1-\mu^\ell)^2\). The absolute coefficient sum of its numerator is bounded by \(\prod_{\ell\ge0}(1+\mu^\ell)\). Summing costs the convergent series \(\sum_{m\ge0}\mu^{T_m}\). At a later node the exponent gain after division is \(T_{k-j+1}\). These arguments work with any fixed \(0<\mu<1\).
* **51–62.** The normalization gives \(1\le \|q\|_1\), hence the lower bound on \(M\) by interpolation. The second inequality follows by summing cardinal values. For the tail, \(j\le d\) gives \(\mu^{ln}\le\mu^{ld}\le\mu^{lj}\). The buffer supplies a factor \(\mu^{m(m+1)/2}\) beating the worst head loss when \(C_0\) is large enough. Applying the polynomial to the first \(k+1\) rows costs \(s^{-k}\). Since \(T_k-T_d=dm+T_m\), all losses are within \(O_\lambda(dm)\) in the logarithm.
* **64.** The coefficient norm of the cardinal at \(a_d\) on the translated nodes actually costs only \(C\mu^{-dm}\), since its denominator has \(m\) differences with the same dominant magnitude \(\mu^d\). The weaker printed exponent is valid. Its tail gains \(T_{m+1}\). The lower bounds transfer from \(b\) to \(B\) by discarding the first \(b-B\) rows and multiplying by \(s^{b-B}\) before taking the infimum over the same unit vectors. The bound of §251 covers the early prescribed rows.
* **66–76.** The matrix with \(d\) rows and \(d+1\) columns has a real unit null vector. A monic normalization could fail here. Testing the vanishing rows gives the printed equality. For \(j<d-m\) the power gain is at least \(T_{m+1}\), and the exponent \(l(n-j)\) has the favorable sign even for large \(B\).
* **78–85.** The short interpolant is bounded at all later nodes by cardinal summation, so its size can be absorbed into \(M'/2\). The remainder on each monomial has at most one variable of modulus one in the complete homogeneous factor. The absolute coefficient of every degree is bounded by \(\prod_{\ell\ge1}(1-\mu^\ell)^{-1}\), including the extra distinct evaluation node. The Euclidean unit normalization costs only \(\sqrt{d+1}\). The second interpolation step applies to \(t^i\) on the full \(d\) nodes, using the same uniform coefficient bound. Weighted summation of the resulting residual costs at most \((1-s^2)^{-1/2}\).
* **87.** When \(B<J\), padding by \(x^{J-B}\) preserves the Euclidean normalization and exactly shifts the residual. The bounded offset changes triangular exponents by \(O_\lambda(d)\). Every fixed order with no missing coefficients has \(n_d=d\) in §245, and the orbit amplitude in §197 converts the leading power to \(\mu^{2Bd}\) times a bounded factor. Finally both sides of the growing-order Hankel estimate give \(H=O_\lambda(dN)\). Theorem 62 contributes at most the stated \(\sqrt{dN}\) error.

### A necessary distinction for density-one arguments

Removing the exceptional set in the full quantifiers of Theorem 63 requires absence of **every** missing positive Taylor index. If the first missing coefficient occurs at \(d\), the index \(n_d\) in §245 is strictly larger. For that fixed \(d\), Theorem 52 with free feedback gives
\[
 \log(\mathcal F_{B,d}/p_N)=2n_d B\log\mu+O_\lambda(1)
 \quad(B\longrightarrow\infty).
\]
The discrepancy with Theorem 63 would be of order \(B\), exceeding its \(O_{\lambda,d}(\sqrt B)\) error. A density-one hypothesis alone permits finitely many missing indices. Even in a growing-order result, density one alone supplies no prescribed rate on the number of skipped indices. This is a limitation of the hypothesis, not evidence that a coefficient vanishes for the actual optimizer.

## III. Theorem 64 and its interval verification

* **Segment96 lines 1–17.** All three conditions refer to the original coordinate zero. An eventually convergent representation on a late suffix alone would be insufficient. The radius conclusion under eventual signs and the finite witness address the two directions separately.
* **19–26.** The comparison in §147 gives a continuous nonincreasing map on the box. The right endpoint of the first cell is positive and the cell is mixed for every prescribed boundary in the box. Its upper interior zero is simple by strict convexity. At a shared successor the right-hat derivative from the preceding cell is strictly positive at \(x\), and elsewhere the right-hat integral is nondecreasing. This rules out a plateau, including one starting at zero. Endpoint convergence follows from the subcritical part of §147. The image of every iterate is bracketed by the corresponding endpoint iterates, which yields uniform convergence. The multiplier is negative, so the factor \(z^{-n}\) cancels exactly the parity of the monotonicity of \(M^n\). This proves the asserted orientation of \(w\).
* **28–30.** Consecutive late coordinates are analytic in \(w\), even before analyticity of the physical inverse is known, by the definition of that coordinate and the conjugacy. For backward reconstruction the implicit derivative in the earlier height receives a strictly positive contribution from the upper switch at each step. At an initial zero, strict convexity and a negative interior value force strictly negative initial slope. Thus the lower root is simple there. Continuing the polynomial signed-hat integral through that endpoint is legitimate for an analytic extension. Its derivative contribution there vanishes by the right-hat factor. The compact segment is covered by local inversions agreeing with the continuous physical coordinates.
* **32–36.** Subtracting finitely many coefficients preserves real analyticity on the segment. Each differentiated nonnegative series tends monotonically to the corresponding finite derivative at a putative first positive boundary point. Summing the Taylor expansion there at a small positive increment and exchanging nonnegative terms gives convergence past the putative radius. The resulting measure has finite mass since \(w_*<R\), and \(z^j\in[-\mu,1]\).
* **38–44.** The proposed witness has degree \(m+n\), so it is tested by a finite section. Every product moment is at index at least \(2m\). For one sufficiently late \(m_0\), the terms after division by \(\mu^{2mn}\) are dominated for \(m\ge m_0\) by a constant times \(|b_j|\mu^{2m_0(j-n)}\), a summable series over \(j\ge n\). The leading term has the wrong sign and is nonzero. The signs of \(z^j\) cannot reverse the conclusion because all shift powers are even. Infinite support makes the Gram matrices strictly positive. The separate finite sign test has exactly the scope stated.
* **46–52 and recheck96.py lines 12–112.** A retained monomial uses position \(21i+j\) with \(0\le j\le10\). Multiplication keeps distinct parameter powers through 20 in each block. The integer product bound is strict against the half-base. After adding the full bias every lane lies between zero and base minus one, including negative convolution coefficients. The long product uses sufficient precision and traps inexact arithmetic. The short case is direct integer convolution. Divisions and discarded lanes are charged to the absolute norm. The inverse check uses the lower modulus \(2|p_0|-\|p\|\) and the reciprocal Neumann series. The scalar square root is validated by substitution. The entire series and derivative are bounded by the tested factorial tails.
* **recheck96.py lines 113–225.** Decimal design and interpolation produce proposals only. The stationary coefficients \(u,v,r,z,Q,A\) and box bound are reevaluated in the enclosing arithmetic. The lower switch uses the negative slope, the upper switch the positive slope. Their signs reconstruct both stationary derivative weights. The shifted low jets use the affine switch equation and the mixed hat row at every degree after one, whose identity follows from the multiplier equation.
* **Segment96 lines 52–65 and recheck96.py lines 226–270.** The discrepancy charge at lines 226–227 covers replacement of twelve rows by their exact jets, because the errors are added in absolute sum. The first three equations depend on shifted inputs and their present Jacobian omits the delayed derivative. On corrections flat through degree eleven it costs at most \(8(.55)^{12}\). The second system has fixed delayed data. The six equations and their Jacobian are the identities of §§261–262. In particular the odd discriminant derivative contains the signed cube of \(Lq\) at line 258. The two contraction bounds are below .265 and .467. Rounding the radius upwards gives a center displacement at most half the radius. At zero the inverse bound is \(30/(1-1/20)<32\), valid also for the branch identification at fixed delayed data.
* **Segment96 lines 67–71 and recheck96.py lines 271–296.** A bracket for one real parameter does not imply small parameter-series norm of the unknown root. At each evaluation, take a constant perturbation of the interpolating proposal realizing that root. Lines 278–281 charge the full possible perturbation. All later inequalities are valid for every such perturbation at its target parameter. Backward division by \(1-w/\rho\) at this target costs \(.93/.07<14\). The polynomial proposal for the square root can drop uncertainties because the final residual is checked against the whole enclosure. The binomial bound also proves the square root invertible.
* **Segment96 lines 73–81 and recheck96.py lines 297–316.** The worst step in the first twelve binomial ratios occurs at \(m=37\). The later endpoint bound decreases starting at \(n=48\). Separately charging the \(n\)-th coefficient of the constant term of the square root is covered by the same factor 320. The limit of the normalized high coefficient follows by dominated convergence at each parameter. The first 47 signs are computed directly after multiplying the coefficient by \(\rho^n\). The two evaluations at \(.86\rho,.93\rho\) are strictly on the physical side of the square root. The shifted lower switch bound ensures \(J>0\), and the boxed endpoint estimates exclude losing an interior switch before reaching zero. The special one-lag ratio bracket is still restricted to the exact tie.


## IV. Stronger result on \(0<\lambda\le 1/10\)

The preceding cone proof can be sharpened by keeping the degree-two ratio separate and pairing the other coefficients before bounding the quotient. The stronger conclusion holds on **the whole interval \(0<\lambda\le .1\)**. The numerical inequalities below use decimal rationals. They are uniform over the interval and require no sampling. All notation and the exact series identities (2) are as in Part I. Write \(c_i\) for the scalar \(c\) at \(x=z^i\), and \(R_i=a_i/t_i\). The new induction is
\[
 \begin{array}{c|c}
 i & R_i\\ \hline
 1 &[1,1.063]\\
 2 &[1,2.7]\\
 3,4 &[1,2.45]\\
 i\ge5 &[.937,2.45]
 \end{array}
 \qquad a_i,t_i>0,\qquad [a^2]_i\le3.4a_i.
 \tag{3}
\]

### Scalar controls and the first degree

Here \(0<\alpha\le.025,\ .999\alpha<\chi\le\alpha,\ r\ge.9,\ s\ge.95\), and \(1\le J\le1.00042\). Thus \(\beta>3.165\) and \(\mu<.36\). Also \(s\mu<1/3\), since \(s\mu+(s\mu)^{-1}=\beta/s>10/3\) by §74. From the integral for \(S\) and \(\cosh\alpha<1.000313\),
\[
 1\le S<1.000105,\quad \alpha/3\le S'\le .334\alpha,\quad
 1/3\le S''\le\cosh(\alpha)/3,\quad 0\le S'''\le .201\alpha .
\]
In particular \(S'/\alpha\le S''\) by the series and \(S''-S'/\alpha\le(\cosh\alpha-1)/3\le .168\alpha^2\).

To prove \(c_1\ge1\), put \(\mu_*=(1+\chi)/(3-\chi)\). For \(\mu\le\mu_*\), the formula \(r=((1-\chi)/(1+\chi))^2\) gives \(k(-\mu)\ge k(-\mu_*)>1\), since \((1-\chi)(3+\chi)<(1+\chi)(3-\chi)\). Also \(k(-\mu)\le2\), so \(g>0\). The degree-one version of (2) requires \(c_1=\eta\) since \([at]_1=0\) and \(t_1\ne0\). But \(k>1\) gives \(\eta>1\) whereas \(\mu\le\mu_*\) gives \(c_1\le1\). Hence \(\mu>\mu_*>1/3\) and \(1<c_1<1.063\). The argument for positivity of the first coefficient in Part I still applies.

### Quadratic coefficients

For any \(n\ge2\) write \(H=H_2+H_3+\dots\), where \(H_m\) is the contribution of total degree \(m\) from the displayed expansion in Part I, divided by \(gA\). Put \(p=[a^2]_n/A,\ q=[t^2]_n/A\). With \(h=(p-q)/2\) one has
\[
 H_2=U_*p+V_*-W_*q,\quad
 U_*=\frac{\cosh\alpha-\alpha k S''}{2g},\quad
 V_*=\frac{\sinh\alpha-(1+\alpha k)S'}g,\quad
 W_*=\frac{(2+\alpha k)S-\cosh\alpha}{2g}.
\]
For \(1.79\le k\le2.5\), \(g>.979\) and
\[
 0\le U_*-\tfrac12\le .00011,\qquad
 .644\alpha\le V_*\le .682\alpha.
\]
Indeed \(2g(U_*-\tfrac12)=\alpha S'-\alpha k(S''-S'/\alpha)\). For the mixed term use \(\sinh\alpha=\alpha S\) and \(S'/\alpha\le 1.000313/3\). Also
\[
 2g(W_*-\tfrac12)=\alpha k S+(k-\alpha)S'.
\]
Thus \(W_*-\tfrac12\le1.71\alpha\) in this range.

For \(n=2\), \(.381<c_2<.4\), \(2.419<k\le2.5-\chi\) using \(r\mu^2<1/9\). It follows that \(2.419<\eta<2.521\) by \(\eta=k+(k^2-1)S'/g\). Only \(H_2\) contributes, \(p=c_1,\ q=1/c_1\), so
\[
 -1.07\alpha\le H\le .08.
\]
Both numerator and denominator of \(t_2=(c_2+H)A/(\eta-c_2)\) are positive. The ratio \(c(\eta+H)/(c+H)\) exceeds one by the same bounds and is at most \(.381(2.521-.02675)/(.381-.02675)<2.7\). The upper bound uses the negative lower endpoint of \(H\), at which the ratio decreases in \(c\). We also have
\[
 t_2\le\frac{(.4+.08)1.063}{2.419-.4}t_1^2<.26t_1^2,\qquad
 [a^2]_2/a_2\le 1.063/.381<3.4 .
\]

### Uniform nonlinear bounds from degree three on

For \(n\ge3\) we have
\[
 .477<c<.549,\qquad 1.79<k<2.07,\qquad g>.982,\qquad
 -.058<\eta-1/c\le0 .
\]
Use \(-.36^3\le x\le .36^4\). In the expression for \(k-1/c\) in Part I, the correction to \(-2\chi\) is bounded below by \(-16\alpha(.36^4)/(1-.36^4)^2\). For \(x\ge0\) the correction is nonpositive and \((k^2-1)S'/g\le(2.07^2-1)(.334/.982)\alpha\). For \(x<0\) bound the correction by \(16\alpha(.36^3)\) and use \(k<2\) in the other term. The same formulas give \(c_3>.53\), and \(c_n>.491\) for \(n\ge5\) since then \(x\le .36^6\).

Assume (3) at smaller indices. Thus \(t_i\le T a_i\) with \(T=1.07\), \(p\le2.7,\ 1/2.7\le q\le T\). We claim
\[
                 -.035 < H-h < .048. \tag{4}
\]
Here are explicit bounds for each part.

1. Since \(1.79<k<2.07\), now \(1.17\alpha\le W_*-\tfrac12\le1.41\alpha\). The quadratic discrepancy is bounded below by \((.644-1.41 T)\alpha>-.022\) and above by \(.00011(2.7)+(.682-1.17/2.7)\alpha<.0066\).
2. In degree three, the parenthesized factors in Part I for \(j=3,2,1,0\) lie respectively in \([0,.026],[.648,.668],[0,.026],[-2.054,0]\). This follows by the integral derivative bounds above. We have \([a^2t]_n\le3.4 A\), \([a^3]_n\le2.7[a^2t]_n\), and \([at^2]_n,[t^3]_n\) cost at most \(T,T^2\) times \([a^2t]_n\). Consequently
\[
 \frac{.085}{.982}\left(\frac{.648}2-\frac{2.054T^2}{6}\right)
 \le H_3 \le
 \frac{.085}{.982}\left(\frac{.026(2.7)}6+\frac{.668}2+\frac{.026T}2\right).
\]
These endpoints lie inside \((-.006,.032)\).
3. For degree four and \(j=4,3,2,1,0\) the respective factor bounds are \([0,1.001],[0,.026],[0,.335],[-.026,.026],[-3.054,0]\). Use \([a^3t]_n\le3.4^2 A\) and replace the other powers as above. The lower bound is \(-(.085)^2(.026 T^2/6+3.054 T^3/24)/.982>-.0012\) and the upper bound is \((.085)^2(2.7(1.001)/24+.026/6+.335T/4+.026 T^2/6)/.982<.0016\).
4. All higher degrees together cost at most
\[
 \frac{2.7(1.026)}{.982}
 \sum_{m\ge5}\frac{(.085)^{m-2}(2.07)^m(m+1.1)}{m!}<.0035
\]
by the pair contractions of Part I and the uniform derivative bound \(e^\alpha<1.026\). The successive ratios are below .035. These four estimates imply (4).

### Pairing and induction

For any pair \(i+j=n\), write \(h(i,j)=(R_iR_j-1)/(R_i+R_j)\). Then \(h\) is the weighted average of these values with positive weights \(a_i t_j+t_i a_j\), using all ordered pairs. This formula is increasing in each individual ratio. The diagonal pair is counted once in the ordered sum.

At \(n=3\), \(0\le h\le(1.063\cdot2.7-1)/(1.063+2.7)<.50\). At \(n=4\) the mixed pair has \(h(1,3)<.457\), and \(h(2,2)<1.165\). The mixed contribution has weight at least that of the diagonal one, since
\[
 a_1t_3+a_3t_1\ge c_3 a_2t_1^2>.53 a_2t_1^2>2a_2t_2.
\]
Hence \(0\le h<.812\). For both degrees use \(-.035<H<.86\) and \(-.058<\eta-1/c\le0\) in the ratio formula from Part I. They give \(1<R_n<2.45\). For example the lower endpoint exceeds one since \(.14(1-c)>.058 c\) for the permitted \(c\), and the upper endpoint is bounded by \((1-.035\cdot.477)/(.477-.035)\).

For \(n\ge5\) at least one member of every pair has index at least three. We obtain
\[
 \frac{.937-1/.937}{2}-.035 < H <
 \frac{2.7\cdot2.45-1}{2.7+2.45}+.048 .
\]
With \(c>.491\) and the same bounds on \(\eta-1/c\), the ratio exceeds .939 and is less than 2.434. For the lower bound substitute the upper endpoint for \(H\), then \(\eta-1/c=-.058\), then the smallest \(c=.491\). For the upper bound substitute the lower endpoint, then \(\eta-1/c=0\), then the same smallest \(c\). These directions follow by differentiating the fractions. Throughout these steps \(c+H>0,\ \eta-c>0\), so both unknown coefficients are positive.

Finally \(H\ge p/2-.65\) from (4) and \(q\le1.07\). At all degrees \(n\ge3\)
\[
 \frac{[a^2]_n}{a_n}
 =\frac{p(\eta-c)}{c(\eta+H)}
 \le\frac{2.7(2.10-.477)}{.477(2.10-.65+2.7/2)}
 <3.4 .
\]
For this inequality first increase \(p\) to \(2.7\) after replacing \(H\) by its lower bound, then use monotonicity in \(c,\eta\). This proves (3). The final exponential bound in Part I now uses \(a_n\ge a_1(a_1/3.4)^{n-1}\) and \(t_n\ge a_n/2.7\). The conclusions about Theorems 63 and 64 therefore hold throughout \(0<\lambda\le .1\) with no exceptional set.


