# Switch cones, extension and review

This note starts with a new computer-assisted argument. The later sections audit Theorems 69 and 70 from edition 97. Line numbers count blank lines.

## Extension to a quarter

**Proposition.** For every \(1/10\le\lambda\le1/4\) the width and center coefficients in Section 308 are strictly positive in every positive degree. In the notation of Theorem 72, both the Hankel test and the strict signs of the height therefore hold. With Theorem 69 this gives its full conclusion for \(0<\lambda\le1/4\).

**Certificate.** Run [extend98.py](../computations/extend98.py) with [jets97.py](../computations/jets97.py) in the same directory. The program checks 30 closed intervals of equal width \(1/200\) with Arb and the Taylor enclosures of Section 314. The [transcript](../computations/extend98.log) gives a minimum final signed margin above \(3/1000\). All estimates below are for a fixed, arbitrary parameter in a single cell. The program verifies each scalar test throughout the cell.

**Proof.** Set \(Q_i=1/c_i\), \(b_i=t_i/a_i\), \(A_i=[at]_i\). The letter \(b_i\) here is a slope ratio. Normalize the argument by \(a_1=1\). Put
\[
 L=485/1000,\qquad U=974/1000,\qquad M=33/10.
\]
The simultaneous induction asserts positivity of \(a_i,t_i\), \(L\le b_i\le U\) for \(i\ge3\), and \([a^2]_i\le M a_i\) for every \(i\ge1\). The function `initial` evaluates the original switch recurrence through 12 by the formulas of Section 314 without powers of \(\varepsilon\). This is the same algebra with \(f=g_i=1\) and \(D_n=1-z^{n-1}\), starting with \(X_1=-\lambda^2\) and finally dividing both switch coefficients by the \(n\)-th power of their first width. The script checks all these assertions through 12 as well as \(L<b_1<1,\ 0<b_2<L\).

For \(n\ge13\) suppose the assertions hold through \(n-1\). Use
\[
 Q=Q_n,\quad k=k_n,\quad \eta=\eta_n,\quad g=g_n,\quad G=[at]_n H
\]
from Sections 308–309. The width equation gives \(A_i=(Q_i-b_i)a_i\) for earlier indices. Thus
\[
 a_{n-1}\ge\frac{b_1+L}{Q_{n-1}-L}\,a_{n-2},
 \qquad 0<\frac{a_2 a_{n-2}}{a_{n-1}}\le
 \omega=\frac{a_2(\overline Q_{12}-L)}{b_1+L}.
\]
Here \(\overline Q_h\) bounds \(Q_i\) for \(i\ge h\), using \(|z^i|\le\mu^h\). Every pair except those containing 2 has mean ratio \((b_i+b_j)/2\ge L\). Pair 1 compensates for pair 2 since \(b_1-L>\omega(L-b_2)\). Consequently \(A_n\ge L[a^2]_n\). This comparison will also bound the higher nonlinear terms.

For \(m\ge2\) let \(e_j\) be the elementary symmetric polynomial of degree \(j\) in \(x_1,\ldots,x_m\), and define
\[
 d_m(x_1,\ldots,x_m)=
 \frac{\alpha^{m-2}}{m!\,g}
 \sum_{j=0}^m e_j(x)
 \left(\cosh^{(m-j)}\alpha-(j+\alpha k)S^{(m-j)}(\alpha)\right).
\]
The homogeneous term of \(G\) is exactly the sum of
\(a_{i_1}\cdots a_{i_m}d_m(b_{i_1},\ldots,b_{i_m})\)
over ordered compositions of \(n\) into \(m\) positive parts. This follows by averaging the \(j\) factors of \(t\) over all placements. In particular \(d_m\) is affine in each argument separately.

Write \(D=[b_2,\max(b_1,U)]\), enlarged outward as in the program. For \(4\le m\le6\) some part is at least three, so one argument lies in \([L,U]\) and all others in \(D\). Enclose \(d_m\) by its vertex range \(I_m\), enumerating the remaining endpoints by multiplicity. Since
\([a^m]_n\le M^{m-2}[a^2]_n\)
by successive convolution with a positive-degree factor still present, the total contribution of all orders \(m\ge4\), divided by \(A_n\), belongs to
\[
 \mathcal E=
 \sum_{m=4}^6 \frac{M^{m-2}}{L}\operatorname{hull}(0,I_m)
 +[-1,1]\frac{(\alpha M)^5\,2^7 e^\alpha(8+\alpha k)}
 {gL\,7!(1-\rho)},\qquad
 \rho=2\alpha M\frac9{64}.
\]
Indeed \(0<b_i<1\), and the absolute bound on \(d_m\) uses
\(\sum_j e_j\le2^m\), \(|S^{(h)}|,|\cosh^{(h)}|\le e^\alpha\). Successive majorant terms from 7 on have ratio at most \(\rho<1\). The derivatives \(S^{(j)}\) needed explicitly for \(j\le6\) use terms \(h<30,\ h\equiv j\bmod2\) of \(\alpha^h/(h!(h+j+1))\). The tail is less than \(2/(10^{30}30!)\) since \(0<\alpha<1/10\).

The cubic term needs a finer bound. Put
\[
 C_i(y)=\frac1{a_i}\sum_{p+q=i} a_p a_q d_3(b_p,b_q,y).
\]
For \(i\le4\) use this expression, including \(C_1=0\). For \(i\ge5\), \(C_i(y)\) is \(Q_i-b_i\) times a weighted average of
\[
 \frac{2d_3(u,v,y)}{u+v},\qquad
 u\in[L,U],\quad v\in D .
\]
The weights are \(a_p a_q(b_p+b_q)/2\), of sum \(A_i\), with the partner of index at least three placed first. The endpoints suffice by separate linear fractional dependence with positive denominators. The averaging weights are independent of \(y\).

For \(i+j=n\) put \(x=b_i,\ y=b_j,\ W=(x+y)/2\), and take the actual remainder \(e\in\mathcal E\). Define
\[
 F_{ij}=d_2(x,y)+\tfrac12(C_i(y)+C_j(x))+eW,\qquad
 P_{ij}(B)=(Q-B)F_{ij}+(1-B\eta)W .
\]
Then \(G=\sum_{i+j=n}a_i a_j F_{ij}\) by symmetry, including the diagonal. No powers of \(a_n\) enter these formulas. The linear equations give
\[
 (Q\eta-1)a_n=\eta A_n+G,\qquad
 (Q\eta-1)(t_n-Ba_n)=\sum_{i+j=n}a_i a_j P_{ij}(B).
\]
The program verifies \(Q\eta>1,\ g>0,\ Q>U\). With sign \(+1\) at \(B=L\) and \(-1\) at \(B=U\), it verifies strict positivity of the signed margins for the following cases.

* For \(i=3,4,\ j\ge5\), use the computed \(b_i,C_i\) and both endpoints of \(b_j\). For \(i,j\ge5\) test both endpoints of both slopes.
* For \(i=1\) test \(P_{1,n-1}\) and \(P_{1,n-1}+\omega P_{2,n-2}\) at all endpoints of the two large-index slopes. The true ratio of weights is between 0 and \(\omega\), so the combined margin has the desired sign. The same applies to the reflected ordered pairs.

These vertex tests are valid because the inner average for each \(C_i\) can be held fixed while ranging the outer \(x,y\). The expression \((Q_i-x)\) times that average evaluated at \(y\) is separately affine in \(x,y\). The interval enclosures at the vertices allow every inner choice independently. The same reasoning applies with \(i,j\) reversed, and to diagonal terms by enlarging to independent arguments. The checks cover every pair since \(n\ge13\).

Thus \(La_n<t_n<Ua_n\), which implies \(a_n,t_n>0\). Finally
\[
 [a^2]_n\le A_n/L=(Q-b_n)a_n/L\le (Q-L)a_n/L < M a_n.
\]
The last strict inequality is verified on each cell. This closes the induction. Theorem 72 gives the conclusions for the height and approximation errors.

**Additional checks.** With 230-digit arithmetic at rates \(.10,.12,.17,.20,.25\) and degrees 3 through 18, I separately expanded all monomials of the chord forcing, equated its first two homogeneous pieces to the grouped \(d_2,C_i\) sum and compared the full residual with the unscaled switch recurrence. Both normalized discrepancies were below \(10^{-100}\) in the 80 cases. These point tests are diagnostics. The proof uses the interval checks and induction. The same constants failed the signed margin test on \([.300,.305]\). The preconditions failed on \([.350,.355]\) and \([.400,.405]\). Failure of this test says nothing about the actual signs in these intervals.

## Theorem 69 in detail

The argument in [Cone97.tex](../paper/Cone97.tex) survives, including the narrow lower bound on \(R_n\). [cone97.py](../computations/cone97.py) replays all 27 rational checks. It checks selected substitutions. The remaining inequalities and dependencies were recomputed separately.

* **Lines 1–29.** Since \(V-U=(1+a)/2\), the half-difference in the exponents is \(\alpha(1+a)\). Subtracting the chord equations gives \(B_*=\lambda Qe^{-\lambda C}S(b)\), with stationary value \(1-r\). Averaging gives the displayed height. Multiplying the hat equation by 4 leaves the nonconstant term \([2(1+x)+\chi(1-x)]a_n-(1-x)(t_n+[at]_n)\). In the second equation one freezes \(k_n\) over the full extraction. Both \(S,S'\) are positive at \(\alpha>0\), hence \((B_*)_1>0\) forces \(t_1>0\) by \(a_1=c_1t_1\).
* **Lines 31–47.** The two linear coefficients before division are \(\alpha^2(S-kS')\) and \(\alpha^2(S'-kS)\). The factor \(\ell\) comes from multiplying the exponential by \(t\), including zero contribution when \(\ell=0\). Each nonlinear term uses only strictly earlier indices. The quotient \(R_n\) can be taken after checking \(c+H>0\).
* **Lines 49–55.** Substitution of \((1-r)/\lambda=sJ\) into the multiplier in Section 313 gives the displayed \(\beta\). The smaller positive root is bounded by direct substitution at \(.36\). Also \(\beta/s\) exceeds \(10/3\) since \((1+r)/s=2\cosh(2\alpha)>2\) and \(J\ge1\). In the polynomial for \(s\mu\), evaluation at \(1/3\) now gives the strict bound. At \(\mu_*\), \(c=1\) and \(k-1=\chi(1-\chi)>0\) exactly. As \(\mu\) increases, \(c(-\mu)\) increases and \(k(-\mu)\) decreases. For \(k>1\) in this range, \(g>0\) and \(\eta>1\), proving the contradiction. Equality \(c_1=\eta_1\) comes from the nonzero linear solution.
* **Lines 57–58.** Integrating derivatives of \(\cosh(vu)\) gives the stated bounds, using \(\sinh(\alpha u)\le\alpha u S(\alpha)\). In particular \(S''-S'/\alpha=\int_0^1u^2(\cosh(\alpha u)-S(\alpha u))\,du\) lies between 0 and \((\cosh\alpha-1)/3<.168\alpha^2\).
* **Lines 60–70.** The \(a^2,at,t^2\) coefficients agree after accounting for the two factorials. The sign in \(2g(U_*-1/2)\) is correct. Its lower bound uses \(\alpha^2(1/3-2.5\cdot .168\alpha)>0\). For \(V_*/\alpha\), the direct lower and upper estimates are \(>.64505\) and \(<.68108\). The upper estimate on \((W_*-1/2)/\alpha\) is \(<1.70341\).
* **Line 72.** At \(n=2\), \(r\mu^2>.9/9\) gives \(k>2.419\), whereas \(r\mu^2<1/9\) gives \(k\le2.5-\chi\). The subtraction of \(\chi\) matters for \(\eta<2.521\). Here \(p=c_1,\ q=1/c_1\), so the lower bound on \(H\) uses \(.644-1.71>-1.07\) and the direct upper bound is \(<.07831\). For the upper bound on \(R_2\), first decrease \(H\) to \(-.02675\), then decrease \(c\) to \(.381\). The lower bound uses \(c>.381\), \(\eta>2.419\) and \(H\le.08\). Also \(A_2=c_1t_1^2\), so \(t_2/t_1^2\le.48(1.063)/2.019<.26\).
* **Lines 74–82.** The worst positive \(x\) in this range is at degree four. For the upper bound on \(\delta=\eta-1/c\) the positive correction when \(x<0\) is at most \(\alpha(16\cdot.36^3+3\cdot.334/.982)\), below \(1.998\alpha\). When \(x\ge0\) the correction is bounded by \((2.07^2-1).334\alpha/.982\). For the lower bound drop the positive \((k^2-1)S'/g\). The tighter interval for \((W_*-1/2)/\alpha\) follows from lower and upper estimates \(>1.18904\) and \(<1.40611\). Weighting \(R_i\) or \(1/R_i\) by the corresponding cross products bounds \(p,q\). In bounding \(H_2-h\), retain the negative correction proportional to \(q\) even at the upper endpoint.
* **Lines 84–105.** The odd derivatives of \(S\) are bounded by \(\alpha S(\alpha)/(j+2)\), the even derivatives by \(\cosh\alpha/(j+1)\). In the narrow cubic \(j=2\) entry, \(1-(1+.025\cdot2.07)1.000313/3>.648\). The cubic \(j=1\) entry is nonnegative by \((2+.025\cdot2.07).334<1\). At quartic \(j=1\) both signs must be allowed, and the interval does so. For the negative cubic estimate use \([t^3]_n\le T^2[a^2t]_n\) before bounding the common factor. Each collapse of \([a^2]_i\) leaves a positive-order factor, hence \(i<n\). The quartic estimates include \(T^3\) on \([t^4]\) and \(2.7\) on \([a^4]\). The remaining binomial sum contributes \((1+T)^m\) and the largest consecutive ratio is at 5. The stated combined offsets follow by addition.
* **Line 107.** The normalized weights sum to one after division by \(2A\). The mixed pair is counted twice and the diagonal once. One mixed weight alone exceeds the diagonal using \(c_3>.53>2(.26)\). This gives the stated bound on \(h\). For \(n=3,4\), retain the relation \(\eta=1/c+\delta\). At \(H=.86,\delta=-.058\) the minimizing \(c=.549\) gives \(R>1.02221\). At \(H=-.035,\delta=0\) the maximizing \(c=.477\) gives \(R<2.22468\). Treating \(c,\eta\) as fully independent would lose the needed lower bound here.
* **Lines 109–120.** Differentiating the paired expression in \(R_i\) gives \((1+R_j^2)/(R_i+R_j)^2>0\). At most one partner may have ratio above \(2.45\). For fixed \((H,\delta)\), the derivative of \(R_n\) in \(c\) has sign \(H(H+\delta)-1\). At \(H_{\rm high}\approx1.1382913,\delta=-.058\) this is positive. At \(H_{\rm low}\approx-.10011793,\delta=0\) it is negative. Both extrema therefore use \(c=.491\), giving \(R_{\rm low}>.939318\) and \(R_{\rm high}<2.43256\). Also \(\eta-c>0,\ c+H>0\) throughout.
* **Lines 122–128.** The weaker lower bound \(H\ge p/2-.65\) follows already from \(q\le1.07\) and the offset \(-.035\). The substituted expression increases in \(p\) because \(\eta>.65\). After setting \(p=2.7\) it decreases in \(c\) and increases in \(\eta\), where \(1/.477<2.10\). These steps close the convolution part of the induction without using any term at level \(n\) in its own proof.
* **Lines 130–136.** One ordered summand suffices for the geometric bound. Keeping the linear exponential term in the chord formula gives the claimed constant since \(t_n\ge a_n/2.7\) and \(1-rz^n\le1+r\). Rescaling at a fixed starting index changes logarithmic losses by \(O_\lambda(n)\). In Section 304, \(M=O_\lambda(d)\) and \(h=0\) give \(m=O_\lambda(\sqrt d)\), eliminating the prefix-dependent loss. The earlier fixed-order result covers the finitely many small orders. None of this supplies uniform constants at the endpoints.

## Theorem 70 and its verifier

The proof in [Jets97.tex](../paper/Jets97.tex) and the program [jets97.py](../computations/jets97.py) survive the audit. A fresh replay returned 53 contiguous cells and 64 consecutive strict signs of each kind throughout the open interval. [adverse97.py](../computations/adverse97.py) also returned 448 comparisons to unscaled Arb coefficients and three successful domain rejection tests.

* **Lines 1–13.** The stationary derivative is \((1-r)-\lambda(1-(1-r)t)=\lambda^2 k_t\). The selected root is the stable multiplier. Clearing denominators in the quadratic identity at lines 38–40 and substituting \(r=s^2\) gives zero over the integer polynomial ring in \(s,\lambda\), independently checked with FLINT.
* **Lines 14–21.** The parity exponent is 1 for odd totals and even-even pairs, 0 for odd-odd pairs. The zero-index exponential term uses its unscaled value \(e_0\) because it enters linearly. The first coefficient normalization has the correct sign. The case \(n=1\) has no nonlinear pairs.
* **Lines 23–32.** Differentiating the exponential gives the weight \(i/n\), with a minus sign and a single remaining \(\lambda\) in its stored nonlinear term. In the chord equation the linear coefficient of \(t_n\) is \(\lambda^2 k_t\). The other convolution uses \(1-rz^{n-i}\), not \(1-rz^i\) with the same ordering. Both switch recurrences use the appropriate constant switch. 
* **Lines 33–40.** In the hat equation, terms linear in the switch have factors \(2(1-x)v+2x\) and \(-2(1-x)u-2x\). The divisor is \(A(1-x/z)(1-rzx)\). For \(n=3\), the geometric quotient is 1. The next odd index adds \(z^2\). The order of updating the sum in the program matches this exactly. The cancellation is used for the physical coefficients only when \(\varepsilon>0\).
* **Lines 42–47.** The cell enclosures include formal extensions at zero and slightly beyond onset. The subcritical interpretation only uses the interior. The function \(\tanh(L/2)/L\) decreases for \(L>0\), so the endpoint test is sufficient. The center sign follows from \(t_n=-2([w^n]U+[w^n]V)\), with the same positive scaling on both terms. No conclusion about degree 65 follows from this finite certificate alone.
* **Code lines 5–48.** The polynomial product absorbs all omitted powers by the shifted polynomial evaluated on a ball containing \([-1,1]\), enlarged by a further copy of that ball. Adding the uncertainty to the constant coefficient allows an arbitrary admissible error at each parameter value. The inverse residual is evaluated with the full polynomial product. Square root uses the full difference of squares and checks a positive denominator. The exponential is called only on affine arguments, and its Taylor remainder includes the slope to the 53rd power.
* **Code lines 49–70.** The initial higher-order Horner enclosure is propagated through all 46 iterations. For \(a\) its first omitted coefficient is \(1/47!\), and for \(b\) it is \(1/48!\). The absolute geometric remainder at \(|L|\le.30\) is bounded by \(2/47!<10^{-58}\) before multiplying by \(L^{46}\). A cell that straddled zero in the division branch would fail the inverse check. The program checks both switch slope signs and \(A>0\).
* **Code lines 71–91.** Stored exponentials agree with the analytic recurrence. The variable `g` contains the delayed height term, whereas `g0` contains the parity factors. The code tests both signs in every requested degree before returning a successful count.
* **Code lines 92–114.** All cell endpoints are integers in millionths converted to balls with outward arithmetic. Failed enclosures subdivide only while the integer interval can be split. Adjacency, nonempty cells, start, final endpoint and the upper bracket on onset are checked explicitly.

**Exploratory note for higher rates.** A useful identity might help control how much of the convolution comes from lag one. With \(1<\beta<2,\ C>0\), put \((Df)_i=C(i-\beta)f_{i-1}-if_i\) for a series with zero constant term. Every fixed homogeneous polynomial \(F_m(a,t)\) of degree \(m\) satisfies
\[
 [D F_m]_n=[(Da)\partial_a F_m+(Dt)\partial_t F_m]_n+
 (m-1)(\beta-1)C[F_m]_{n-1}.
\]
This follows by summing the indices of the \(m\) factors. Positivity of \(Da\) from a fixed degree onward would imply \(a_n/a_{n-1}\le C\) there and force a fixed fraction of \(A_n\) to come from lag one. A simultaneous induction for \(Da,Dt\) must handle \( (Da)_1=-a_1\), the varying \(Q_n,\eta_n,k_n,g_n\) and all signed higher terms. I have no invariant bounds for those defects. This idea supplies no additional interval of positivity.
