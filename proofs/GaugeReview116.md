# Analytic gauge and projected grid

This audit of gauge116.py uses the fixed points in Signs104.md and the normalizations in Grid115.md and endpoint111.log. An independent replay with chart115.json passed. The result controls one summand of the physical series. The complementary stationary time still has to be enclosed.

## Cubic coefficient and the logarithmic constant

Write \(Z=-\epsilon\), \(u=(201t/200)^2\), \(Z=Ru(2-u)\), \(l=\log(1+Z)\), \(z=-\exp(l/2)\). Thus \(z^2=1-\epsilon\) and \(h=-l\). The chart is selected at the origin by \(z(0)=-1\). The initial block in source uses the same critical root, parity projections and three residual certificates as signs104.py. The trial Newton series supplies centers only. The fixed points identify the rate \(a\) and \(\beta\) with their physical germs. Only \(a,\beta,l\) enter the remaining calculation.

Use \(A,C\) for the width excess and unscaled center as series in the chart coordinate, both with constant zero and \(C_1=1\). Set
\[
 E_\pm=e^{a(C\pm(1+A))},\quad F=\frac{E_+-E_-}{2(1+A)},\quad
 J=\frac{E_++E_-}2+(2+\chi-C)F,\quad \chi=\tanh a.
\]
For \(x=z^n\), \(r=e^{-4a}\), the two equations at positive degree \(n\) are
\[
 p A_n+(x-1)(C_n+[AC]_n)=0,\qquad (1-rx)J_n-4F_n=0,
 \quad p=2+\chi+x(2-\chi).
\]
The second equation contains the current \(J-4F\) and delayed \(-rJ\). With \(g=\cosh a\), \(b_0=\sinh a\), \(D=ag-b_0\), the partials of \(F\) at zero are \(D,ab_0\). Those of \(J\) are \(ab_0+(2+\chi)D,ag+(2+\chi)ab_0-b_0\). They give exactly the two rows \((p,q),(U,V)\) of rows(x). The first row gives \(A_1=(1-z)/p\).

Logarithmic differentiation gives the known part of each exponential,
\[
 P_\pm=\frac an\sum_{i=1}^{n-1} i(C_i\pm A_i)E_{\pm,n-i}.
\]
The known part of \(F_n\) subtracts the inner convolution of \(A,F\) from \((P_+-P_-)/2\). The missing terms \(i=n\) in both operations have already entered the matrix. The remaining two residuals \(d,h_*\) in rhs enter with a minus sign. Cramer's rule therefore gives numerators \(q h_*-Vd,\ Ud-p h_*\) in that order. The reconstruction at degree two restores the two omitted linear terms before degree three.

For the quadratic determinant \(\Delta(x)=d_0+d_1x+d_2x^2\), the critical characteristic equation gives the germ identity \(\Delta(z)=0\). Hence
\[
 \Delta(z^3)=(z^3-z)(d_1+d_2(z+z^3))=-\epsilon z(d_1+d_2(z+z^3)).
\]
This gives \(T=\epsilon C_3\) without dividing by a series that vanishes at zero. The code uses the even and odd combinations at \(1,-1,0\) to recover \(d_1,d_2\). All denominators used for continuation have verified inverses in the Wiener algebra. The calculation only needs the characteristic identity as a germ.

The exact low zero of \(l\) permits division by \(u\) via cut(2). Thus \(h_e=l/Z=h/\epsilon\), \(h_e(0)=1\). With \(\ell_*^2=\beta/(h_eT)\), \(\beta(0)=1/2\), the code polynomial represents
\[
 Q=\tfrac12\log(2\beta)-\tfrac12\log T+(\beta-\tfrac12)\log h_e .
\]
The physical analytic part is \(\log(\ell_*/\ell_*(0))+\beta\log h_e=Q-Q(0)\). Dropping the constant is legitimate for every positive order. The remaining term in the signed variable is \(+\tfrac12\log(1+Z)\Omega_*(-\log(1+Z))\). The eleven overlaps with the earlier chart use its argument \(-2^{24}R\) per degree. Overlap detects normalization mistakes but cannot establish the identity.

## Inclusion arithmetic

For each call of log_w let \(v=p+e\), \(\|e\|_1\le E\), and \(F_0\ge\|v^{-1}\|_1\) from the Neumann inverse. The test \(F_0E<.01\) gives \(\|p^{-1}\|_1\le F_0/(1-F_0E)\) and
\(\|\log v-\log p\|_1\le F_0E/(1-F_0E)\)
by expanding \(\log(1-v^{-1}e)\). Both constants are positive by the separate constant-term test, fixing the branch. For the midpoint polynomial \(q\), integration from zero has operator norm at most one on the unit Wiener algebra. Therefore
\[
 \|\log v-q\|_1\le|\log p(0)-q(0)|+
 2F_0\bigl(E+\|p'-pq'\|_1\bigr).
\]
No derivative of the unknown error enters. Interval polynomials bound the residual for every representative. The midpoint of a trial log serves only as a proposal.

For \(\eta=(201/200)^2\), the even coefficients divided by \(\eta^j\) supply representatives \(y_j\) of \(Q(u)\), with \(y_j=0\) beyond 439 and total weighted error at most the recorded budget. Taking an even projection is contractive. The bound on the error of the \(p\)-th falling moment follows from \((j)_p(\eta-1)^p\le p!\eta^j\). The implemented bound has an extra safe factor \(\eta^p\). The allowances E1 and E3 include the unrepresented infinite tail.

## Sign and monotonicity

Set \(c_n=\binom{2n}n/(4^n(2n-1))\). Lagrange inversion for \(u=1-\sqrt{1-Z/R}\) gives
\(R^n[Z^n]Q=c_nD_n\), \(D_n=\sum j[ u^j]Q\,w_{n,j}\), where \(w_{n,1}=1\), \(w_{n,j+1}/w_{n,j}=2(n-j)/(2n-j-1)\) for \(j<n\), and \(w_{n,j}=0\) for \(j>n\). The weights lie in \([0,1]\) and increase weakly to one for fixed \(j\). Direct subtraction as in Signs104.md gives
\[
 (2n-5)(2n-3)(D_n-D_{n-1})
 =\sum_{j\ge3} j(j-1)(j-2)[u^j]Q\,w_{n-2,j-2},\quad n\ge3.
\]
The boundary term \(j=n\) follows from \(w_{n,n}/w_{n-2,n-2}=(n-1)(n-2)/((2n-5)(2n-3))\). The interval overlap of two sides is a consistency test. The algebraic identity supplies the deduction.

The finite loop covers 1 through 1000. For \(n\ge1001\) one has \(n-2\ge999\). Lower-bound positive summands by using weights at 999 and negative summands by using one, then subtract the third moment error. This gives a lower bound of 6 on the displayed sum. Hence \(D_n-D_{n-1}>1.5/n^2\). Dominated convergence and the prefix give \(0<D_n<Q'(1)<.548\) from degree four. The coefficient exceptions are 1 and 3. The ratio \(\lambda_n=n^{3/2}c_n/((n-1)^{3/2}c_{n-1})\) satisfies
\(0<1-\lambda_n<1-\lambda_n^2=(3n-4)/(4(n-1)^3)<1/n^2\)
on the infinite range. Thus \(\lambda_nD_n-D_{n-1}>(1.5-.548)/n^2\). The finite ratio tests start at five. Stirling's formula gives the limit \(Q'(1)/(2\sqrt\pi)\), strictly between .15443108731 and .15443108733.

## Projection and tail

Let \(A=2\pi^2\), \(a=n-4\), \(b=L-K\). The even limit in endpoint111.log encloses \(-b\). The long decimal root guard in signs104.py implies \(R_g=.202895118378028313<R\). The two derivatives cancel \((n-2)(n-3)\) in the factorial, giving the multiplier
\(A^{n-1}/(a!\,b\,226\cdot227)\).
Apply it to both \(R^{-n}c_nD_n\) and \(.0485R_g^{-n}n^{-3/2}\). The model is added in the projected residual because the comparison subtracts it.

The prefix retains degrees 225 through 316. From \(n=321\) the sum is bounded by \(t_n\) obtained by replacing the second amplitude with .204. The ratio of successive derivative-weighted terms is at most \(A/(R_g(n-4))<1/3\). The unweighted ratio is smaller. Either square tail costs at most \(9/8\) of the square of the first weighted term. The code uses twice that square. The entire sample tail in absolute value is below \(3t_{321}/2\), so the rectangular inflation by \(2t_{321}\) in each component suffices. Multiplying the inverse DFT by 2048 samples the retained polynomial at positive angles. The forward check applies after the inflation. The finite polynomial alone has exact recovery without aliasing.

Writing \(V,G\) for these two projected series and \(S\) for the stationary contribution after subtracting all eleven endpoint terms gives \(H=S+V+G\). The numerical enclosure of \(\|V+G\|_2\) implies that \(\|H\|_2<10.22\) requires \(193.62786<\|S\|_2<214.06788\). The raw stationary coefficients before that subtraction must satisfy \(s_{225}<-139.408447\) and \(s_{226}>-59.627510\) if the onset is 230. These necessary coordinate conditions and the conditional norm estimate have distinct hypotheses. The grid for \(V\) cannot test the onset by itself.
