# The two-cycle identity and uniform finite-jet estimates

This review addresses Theorem 96 in [Alternation104.tex](../paper/Alternation104.tex) (T), the local reduction of [Cycle104.md](Cycle104.md) (C) and [cycle104.py](../computations/cycle104.py) (P). Lines include blanks. Related references are [Finite-review104.md](Finite-review104.md), Part V (F), [Chart102.md](Chart102.md) (H), [Orders103.md](Orders103.md) (O) and [Shift102.md](Shift102.md) (S).

**Verdict.** The two-cycle identity survives. Its proof needs the exact physical parameter branch, the finite compatibility systems at arbitrary fixed degree, and the identification of the logarithmic coefficients in Theorem 95. It needs neither the infinite-tail certificate in Theorem 97 nor convergence of a sequence of whole charts. The analytic inverse for the cycle is local in a complex neighborhood. In particular, for positive physical \(h\) the two cycle points need not be real. Part IV gives a new uniform bound on the exact coefficients, useful in studying the sequence of nonlogarithmic constants.

## I. Testing the conjugacy at the exchanged pair

**T 28–33, C 7–27, F 92–96.** Fix \(Z=\mu^2-1=-\epsilon,\ h=-\log(1+Z)\) near zero with \(\mu=e^{-h/2}\). Write \(a\) for excess width, \(p=1+a\) for width and \(t\) for center. Subtract the constant separately in each implicit block. Multiplying both second rows by \(\alpha^2\) is legitimate since the critical rate is nonzero. The local maps are exactly the blocks of [Infinity100](Infinity100.md), lines 44–55. For derivatives \(C,B\) at actual inputs, differentiating \(\mathcal B_h(P_h(x))=-\mathcal C_h(x)\) gives
\[
 DP_h(x)=-B(P_h(x))^{-1} C(x).
\]
At zero input the derivative eigenvalues are the roots of the pencil \(\det(C+zB)\). By the exact determinant relation in Part II and the physical scalar equation, these are \(-\mu,-1/(r\mu)\). Indeed the determinant is quadratic, nonzero at the origin and of leading coefficient \(r\det C\), with \(r=e^{-4\alpha}\). Thus both blocks are invertible locally. Taking \(-C^{-1}B\) here would swap the direction of propagation and negate the logarithm used below.

**T 35–48, H 9–20, O 19–21, F 104–110.** Use \(P_h\) for the forward step, distinct from the frame denoted by \(P_h(\xi)\) in O. For every fixed \(m\) the exact retained equations on the analytic physical branch give
\[
 \mathcal C_h(f_{m,h}(\xi))+\mathcal B_h(f_{m,h}(X_h(\xi)))=
 \xi^{2m+1}E_m(h,\xi).
\]
The constant coefficient vanishes because each block was centered. The missing linear equation follows from the rank-one physical pencil. All coefficients are holomorphic in \(h\) locally, so the divisibility is joint. Local inversion of \(\mathcal B_h\) preserves the factor by integration of its inverse derivative on the short joining segment. The two signs of \(X_h\) are fixed by \(X'_h(0)=-\mu\). Set \(h=-\theta^2\) only after forming this identity. At \(\xi=\pm\theta\) the factor \(q+h\) in H vanishes, so \(d_0=1\) and \(X_h(\pm\theta)=\mp\theta\) exactly. The resulting trial points solve the two equations up to \(O_m(\theta^{2m+1})\). No branch of \(\log(q+h)\) is taken at its zero.

**T 50–51, F 112–121.** Put trial points \(u\pm v\), and use half-sum and half-difference of the vector residuals. At zero the half-sum derivative in \(u\) is \(C+B\), the half-difference derivative in \(v\) is \(C-B\), and both cross blocks are zero. The even pair and odd first row solve analytically for \(u,v_a\) with \(s=v_t\) free. The needed factors are \(\det(C+B)\ne0\) and \((C-B)_{11}=2\chi\ne0\), where \(\chi=\tanh\alpha\). Uniqueness gives even \(u\) and odd \(v_a\) in \(s\). At \(s=0\) both vanish for all small \(h\). The last odd residual has the form \(sH(h,s^2)\). Its linear coefficient at fixed \(h\) is the Schur complement
\[
 H(h,0)=\det(C-B)/(2\chi).
\]
Here and only here \(C,B\) refer to the equilibrium. In particular
\[
 H_h(0,0)=-\frac{\det C_0}{4\chi_0}(1-r_0)\ne0,
\]
because \(\det(C-B)=r\det C\,(\mu-1)(1/(r\mu)-1)\). This verifies the transversality even with a moving rate.

**T 55–64, F 123–133.** The half-difference of the trial centers is \(s_m=\ell\theta+O_m(\theta^3)\), \(\ell>0\). The analytic inverse of the first three rows with \(s_m\) fixed bounds the correction by a constant times the residual. This follows from local analyticity in the three residual values as additional parameters. The last row changes by at most the same order. Dividing by \(s_m\) gives \(H(-\theta^2,s_m^2)=O_m(\theta^{2m})\). Comparing the coefficient of \(\theta^2\) is valid for \(m\ge2\) and yields
\[
 H_2(0,0)\ell^2=H_h(0,0).
\]
Thus the exact equation is \(s^2=g(h)=-\ell^2 h+O(h^2)\) on the nonconstant branch. The analytic root in the squared variable is simple. On the cover \(\theta^2=-h\), choose \(s_*=\theta\sqrt{g(-\theta^2)/\theta^2}\) with positive linear term. The opposite choice exchanges the two points. No further solutions arise from \(s=0\) since the first three equations then enforce the equilibrium. Shrink the neighborhood once to exclude any second zero of \(g\). The bounds become \(s_*^2-s_m^2=O_m(\theta^{2m})\), \(s_*-s_m=O_m(\theta^{2m-1})\) by division by \(s_*+s_m\). The remaining variables depend analytically on \(s\), so the exact states enjoy the weaker of these bounds too.

**T 66–76, C 54–65, F 137–147.** At fixed \(h\), differentiating \(X=-\xi d_0^{-1/2}\) gives \(-d_0^{-1/2}+\xi^2(d_0)_q d_0^{-3/2}\). Since \((d_0)_q=D\) at the two points,
\[
 X'_h(\pm\theta)=-1-hD=-e^{h/(1+h\sigma_m(h))}.
\]
Differentiating the restriction \(X_h(\theta)=-\theta\) along \(h=-\theta^2\) would give the wrong derivative. Instead take the partial derivative of the joint identity first. With \(d=X'_h(\theta)\), trial points \(p_\pm\) and tangents \(v_\pm=f'_{m,h}(\pm\theta)\),
\[
 DP_h(p_+)v_+=d v_-+O_m(\theta^{2m}),\qquad
 DP_h(p_-)v_-=d v_++O_m(\theta^{2m}).
\]
The product \(DP_h(p_-)DP_h(p_+)\) on \(v_+\) therefore has residual \(O_m(\theta^{2m})\) at eigenvalue \(d^2\). It is only after moving to \(p_\pm^*\) that this product equals the exact double derivative. Analyticity bounds the additional error by \(O_m(\theta^{2m-1})\). At zero the limiting tangent is the nonzero eigenvector for the simple eigenvalue 1, with the other eigenvalue \(r_0^{-2}\). A holomorphic left eigenvector on the cover can be obtained by taking a nonzero row of the simple eigenprojection. Its pairing with the tangent remains nonzero. Divide by this pairing before invoking evenness. The eigenvalue \(M\) is unchanged by swapping points since the derivative factors are invertible. Hence \(M-d^2\) is even and holomorphic on the cover. Its order is at least \(2m\).

**T 76–83, C 67–76, F 148–152.** The selected logarithm vanishes at one. Since \(d^2=\exp(2h/(1+h\sigma_m))\), the preceding estimate gives
\[
 \log M=2h/(1+h\sigma_m)+O_m(h^m),\qquad
 h/\log M=(1+h\sigma_m)/2+O_m(h^{m-1}).
\]
The reciprocal loses one order. For target order \(n\), choose \(m\) satisfying O and \(m-1>n\) before comparing coefficients. In O 100–106, \(\log h=-\log(1/\epsilon)+\log(h/\epsilon)\). Only the explicitly displayed \(h\sigma_m\log h/2\) contributes a logarithmic coefficient. Consequently \(A_n=-[\epsilon^n]\beta(-\epsilon)\) with \(\beta(Z)=h/\log M\). This is a convergent germ because the exact cycle multiplier is independent of \(m\) and its logarithm has a simple zero. The proof does not assert a common radius for all finite chart systems.

## II. Auditing the independent width-square reduction

**C 7–27, P 21–42.** Put \(y=\chi-t,\ b=\sinh(\alpha p)/p,\ g=\cosh(\alpha p),\ j=(\alpha g-b)/p\). The independent derivatives in width and center give
\[
 C=\begin{pmatrix}2+y&-p\\
 e^{\alpha t}(\alpha pb+(y-2)j)&e^{\alpha t}(\alpha g-b+(y-2)\alpha b)\end{pmatrix},
\quad
 B=\begin{pmatrix}2-y&p\\
 -r e^{\alpha t}(\alpha pb+(y+2)j)&-r e^{\alpha t}(\alpha g-b+(y+2)\alpha b)\end{pmatrix}.
\]
Using \(pj=\alpha g-b\) in both expansions gives \(\det B=r\det C\) with
\[
 e^{-\alpha t}\det C=2y(\alpha g-b)+\alpha b(y^2+p^2-4).
\]
At unit width, zero center, let \(\tau=\tanh(2\alpha)=2\chi/(1+\chi^2)\). The second row of \((C-B)(1,\chi)^t\), divided by \(1+r\), simplifies to
\[
 \alpha b(1-\chi^2)+(2\chi-2\tau)(\alpha g-b+\chi\alpha b)
 = b(1-\chi^2)(\tau-\alpha).
\]
This exact cancellation matters when setting the constant of the inverse series to zero. The determinant quotient is \(1+qz+rz^2\). At onset the positive roots in \(\mu=-z\) are 1 and \(1/r\), so the formula \(2/(q+\sqrt{q^2-4r})\) selects 1. It is locally holomorphic with the specified branch. The first row on the same vector vanishes identically.

**C 29–45, P 76–86.** The sum of the first rows forces \(p_++p_-=2\). Their difference gives \(p_+(\chi-t_+)=p_-(\chi-t_-)=d\). Both widths remain nonzero. The sum of the equilibrium second constants vanishes at every nearby rate by \(\tau(1+\chi^2)=2\chi\). Removing the common \(e^{\alpha\chi}\) leaves the displayed formula for \(f(w)\) in C. The function op reflects the series variable, not the coefficient values. Since \(w\) is odd, \(d,\alpha\) even, it exchanges the states. The odd residual divided by \(w\) is analytic in \(w^2\). This agrees with Part I because the half-difference of centers is \(dw/(1-w^2)\) with nonzero derivative in \(w\) at onset.

**C 47–50, P 89–107.** With the pair ordered from plus to minus, the actual product is \(B_+^{-1}C_-B_-^{-1}C_+\). Conjugation by \(B_+\) gives \(C_-B_-^{-1}C_+B_+^{-1}\). The program obtains \(B\) by subtracting the pencil at zero from the pencil at one, then explicitly multiplies \(CB^{-1}\) using the adjugate. The four reflected products in the trace have precisely the diagonal and crossed off-diagonal entries. The full determinant is \(D=e^{8\alpha}=r^{-2}\). The square root at the origin has value \(D-1>0\), so the rationalized root tends to 1. Reversing both derivative factors would preserve the trace, but using the reciprocal eigenvalue changes the sign of the denominator in the identity.

**C 61–65, the alternative trace proof.** Moving the chart pair to exact first-row constraints costs \(O_m(\theta^{2m+1})\), since the widths stay away from zero. At this intermediate pair both even and divided odd residuals cost \(O_m(\theta^{2m})\) or less. The nonsingular two-variable system controls the error in \((w^2,d)\). The trace is analytic in these variables, so it also moves by \(O_m(\theta^{2m})\). The return matrix on the uncorrected points uses the implicit linear transfers \( -B_\mp^{-1}C_\pm\) even before the states solve the equations. Their product still has exactly the right determinant by the cancellation at each input. The bounded adjugate of the trial matrix minus the trial multiplier, applied to the approximate eigenvector identity, controls the characteristic residual since one tangent component is bounded away from zero. The roots remain separated. This verifies the alternate trace argument without relying on a chosen eigenvector field.

## III. Checking the series implementation

**P 1–18, 45–73, C 78–84.** At \(N=60\) the chosen precision is 500 decimal digits and the real interval half-width used in bracket before outward rounding is \(10^{-460}\). Midpoint Newton steps propose the center. The strict endpoint signs and derivative sign over their hull establish the simple root. Both tests use decreasing functions locally, respectively \(\tanh(2\alpha)-\alpha\) and \(\zeta'(\alpha)\). The latter uses twice the quadratic coefficient to enclose \(\zeta''\). This bracket alone does not establish dominance for any series. The helper vanishes tests inclusion and precision. Analytic identities supply the exact zeros.

**P 110–141, C 86.** In this calculation \(u=s^2,\ Z=Ru(2-u)\). The rate reversion uses \(\zeta'(\alpha_0)>0\) and the verified exact constant above. The function \(a\) in P now denotes the rate. In the two residuals \(E,O\), trial \(w=b_1 s,\ d=d_0+d_1u\) gives the first \(u\) coefficients affine in \(b_1^2,d_1\). The odd residual is \(wO\). Since \(O(0)=0\), the test must divide the coefficient of \(s^3\) by \(b_1\). The doubled-width trial thus requires division by two before subtraction and division by three to obtain the derivative in \(w^2\). Entries p, q, t, h implement the resulting matrix, with residual intercept obtained by subtracting the first column. Its determinant is strictly separated from zero. The solve yields \(W=[u]w^2>0\).

**P 142–165, C 88–90.** Prior \(E,O\) coefficients vanish exactly by induction. Thus the two new residuals are \([s^{2j}]f\) and \([s^{2j+1}]f/[s]w\). A correction at \(w_{2j-1}\) adds \(2w_1\delta w_{2j-1}\) to the coefficient of \(u^j\) in \(w^2\). It leaves the earlier rows unchanged. The correction to \(d\) is in degree \(2j\). The inclusive last step \(j=N+1\) uses power \(2N+3\), available at precision \(2N+4\). No unknown \(w_{2N+3}\) contributes to the odd equation there, since its direct factor would be \(O(0)=0\). The multiplier depends evenly on \(w\). Hence \(M\) through \(u^{N+1}\) is determined. Both logarithms have exact zero constant and zero odd linear coefficient. Stripping two powers leaves precision \(2N+2\) and a denominator with negative constant \(-4R\) in this variable. This suffices for every \(u^j,\ 0\le j\le N\). The program checks each listed radius, the scalar residuals, and the retained characteristic equation.

**P 168–198, C 92–111.** The pullback uses \(u=x/(2-u),\ x=Z/R\). Lagrange inversion gives \(k\binom{2n-k-1}{n-k}/(n2^{2n-k})\) at \([x^n]u^k\). Division by \(R^n\) and multiplication by \((-1)^{n+1}\) are both necessary. The factor \(2^{2n-k}\) divides a product already containing an Arb ball, so no binary floating-point quotient is introduced. The comparisons through 24 are with the printed historical intervals. The finite prefix check gives no independent tail theorem.

**New check.** The separate [direct calculation](../computations/identity105.py) uses \(Z=s^2\) itself. Run with Python 3.12, python-flint 0.9.0 and assertions enabled, from the package root.

    python -B identity105.py

Its [output](../computations/identity105.log) tests five coefficient arrays in direct \(Z\) through order 60. The equilibrium scalar is bracketed by 1,920 bisections, with strict signs, and the rate solved coefficientwise from \(\det(C-\sqrt{1+Z}B)=0\) using its fixed nonzero partial derivative. This avoids reversion. The width is \(1\pm w\), with centers \(\chi-k(1\mp w)\), so \(d=k(1-w^2)\). The first trials use width slopes 1 and 3 and a variation of 2 in \([Z]k\). The even and divided odd equations now have a Jacobian determinant in \((-0.129,-0.128)\). In this parametrization \([Z]w^2\) is between 4.4108 and 4.4109. The analytic argument for the triangular rows is the same divisibility argument proved above. Direct exponential factors \(e^{\alpha(t\pm p)}\) give all derivatives. The program forms the full product \(B_+^{-1}C_-B_-^{-1}C_+\), computes its determinant as a matrix and solves for the multiplier through the characteristic equation, starting at 1. Its \(Z\)-derivative at zero contains \(-2\), as opposed to \(-4R\) in \(u\). The corresponding quotient uses \(-\log(1+Z)\).

For comparison the other calculation is composed with \(u=1-\sqrt{1-Z/R}\). Each of the 305 comparisons for \(\alpha,w^2,d,M,\beta\) overlaps. All 60 resulting signed physical coefficients also overlap the pullbacks. The independent side calls the code under review only to prepare the target arrays and pullbacks. Both sides depend on Arb and the same implicit equations. This is a check of variable choice, signs, determinants, matrix order and series indexing. The analytic justification of the germ remains essential.

## IV. An exact gauge and uniform bounds as the degree increases

This part is a new consequence of Theorem 96. It needs no numerical data on the radius of \(\beta\). It separates the analytic gauge from the potentially divergent transport to the fold.

**Lemma.** Put \(Z=e^{-h}-1\), \(z=-e^{-h/2}\) and
\[
 b(h)=\beta(Z),\qquad
 \sigma(h)=\frac{2b(h)-1}{h},\qquad
 \ell_*(h)=\left(\frac{b(h)}{h\,t_3(h)}\right)^{1/2}.
\]
Here \(t_3(h)\) denotes the cubic coefficient of the physical center with linear coefficient 1, and the square root is positive at zero. Use the analytic substitution of H 9–14 with this \(\sigma\), and the original centered blocks. There are coefficients \(f_j(h)\) such that formally in \(\xi\),
\[
 F_h(\xi)=\sum_{j\ge1} f_j(h)\xi^j,\quad
 \mathcal C_h(F_h(\xi))+\mathcal B_h(F_h(X_h(\xi)))=0,\quad
 [\xi](F_h)_{\rm center}=\ell_*(h),\quad [\xi^3](F_h)_{\rm center}=0.
\]
They are unique as germs, with the same critical coefficients as the compatible jets of O. There are constants \(P,D,\kappa>0\) independent of \(j\), with \(D\ge1\), for which \(f_j\) is holomorphic on a neighborhood of the indicated closed disk and
\[
 \boxed{\displaystyle \sup_{|h|\le\kappa/j}\|f_j(h)\|_\infty
                 \le P D^{j-1}\sqrt{j!}.}                                      \tag{1}
\]
No convergence in \(\xi\) at \(h=0\) is asserted.

**Proof, normalization and removal of the odd divisor.** Both \(b,\sigma\) are holomorphic near zero by Theorem 96. The comparison with any fixed chart of O gives
\[
 b(h)-b_m(h)=O_m(h^{m-1}),\quad
 \sigma(h)-\sigma_m(h)=O_m(h^{m-2}),\quad
 b_m=(1+h\sigma_m)/2 .
\]
By the cubic identity S 48–56, \(h t_3(h)=b_m(h)/\ell_m(h)^2\) for small positive \(h\). Its extension is holomorphic and nonzero at zero since \(\ell_m(0)=\ell>0\). The right sides agree as germs by equality on the positive ray. In particular \(\ell_*-\ell_m=O_m(h^{m-1})\). Use the pencil \(M_h(v)=C_h+vB_h\) at the equilibrium and take \(f_1\) from the analytic first-row kernel at \(z\) with center \(\ell_*\). Explicitly its width component is \(\ell_*(1-z)/(2(1+z)+\chi(1-z))\). The leading vector differs from that of chart \(m\) by \(O_m(h^{m-1})\).

At degree \(j\ge2\), the unknown appears with matrix \(M_h(z^j)\). Every other term is a finite analytic expression in \(h\), the lower coefficients and \(\sigma\). The two roots of the pencil are \(z,-1/(r\mu)\). For each fixed \(j\) the inverse in the punctured germ is regular for \(j\) even and has only a simple pole for \(j>1\) odd. On subtracting the equations through any fixed finite degree \(j\) from the chart equations of degree \(2m\), the difference at row \(i\le j\) has order at least
\[
 m-2-\left\lfloor\frac{i-1}{2}\right\rfloor .
\]
Indeed the substitution is jointly analytic in \(\sigma,h,\xi\), and only odd inversions above one lose an order. Make \(m\) arbitrarily large compared to \(j\). Induction on \(i\) proves removability and agreement with the critical coefficients, including the identically vanishing cubic center by arbitrarily high agreement. This argument uses only the existence of each fixed large chart. Its radius or norm may depend on \(m\). Uniqueness follows in the punctured germ by triangularity.

**Uniform inverse on an outer parameter circle.** Choose \(\kappa>0\) small. All equilibrium quantities and the shift germ are analytic on fixed neighborhoods of \(|h|\le\kappa\) and \(\xi=0\). For \(j\ge2\) the values \(z^j\) on \(|h|\le\kappa/j\) are uniformly bounded and the second root stays separated. On \(|h|=\kappa/j\),
\[
 |z^j-z|=|z|\big|(-1)^{j-1}e^{-(j-1)h/2}-1\big|.
\]
For even \(j\) this is bounded below by a positive constant. For odd \(j>1\), use \(|e^v-1|\ge |v|/2\) on a sufficiently small disk, by the Taylor estimate, and \((j-1)/j\ge 2/3\). This gives a positive lower bound depending only on \(\kappa\), also ruling out any interior zero other than \(h=0\). Shrink \(\kappa\) if necessary so the leading determinant coefficient \(r\det C_h\) is bounded away from zero. The adjugates are uniformly bounded. Hence
\[
 \sup_{j\ge2,\ |h|=\kappa/j}\|M_h(z^j)^{-1}\|\le L_\kappa<\infty .
\]
Induction continues \(f_j\) to the whole disk by the lower-degree equations and the removability just proved. It is important that this inverse bound is used on the boundary, before applying the maximum principle to the solution.

**Uniform majorization.** Let \(P\ge1\) bound \(f_1\). For \(j\ge1\) define \(W_j=P D^{j-1}\sqrt{j!}\). The positive number \(D\) will be chosen after all other constants. The shift has the exact form \(X_h(\xi)=z\xi(1+O(\xi^2))\) uniformly on a small fixed disk. On \(|h|\le\kappa/j,\ |\xi|=a/\sqrt j\) for a fixed sufficiently small \(a>0\), this yields
\[
 |[\xi^j]X_h^k|\le C(\sqrt j/a)^{j-k}\qquad(1\le k\le j).
\]
Indeed \(|X_h/\xi|^k\le \exp(k(|h|/2+C_0|\xi|^2))\) there. Also
\[
 \sqrt{k!/j!}\le(e/j)^{(j-k)/2}\qquad(1\le k<j),
\]
since the geometric mean of the last \(j-k\) integers through \(j\) dominates \((j!)^{1/j}\ge j/e\). If \(\|f_k\|\le W_k\) for \(k<j\), the lower-degree contribution to \([\xi^j]F_h(X_h)\) is at most
\[
 C W_j\sum_{d=2}^\infty(\sqrt e/(aD))^d = O(D^{-2})W_j
\]
by oddness of \(X_h\). For all \(i<j\) the same calculation including the diagonal gives the shifted coefficient bound \(C_1 W_i\), uniformly for large \(D\). The smaller-degree disks contain the current one.

The terms of degree at least two in the two local vector maps have uniform coefficient sums in input order \(p\) bounded by \(C_2 C_3^p\), by holomorphy on a fixed polydisk. For \(j\ge2\) one has
\[
 \sum_{i=1}^{j-1}\frac1{\sqrt{\binom ji}}\le4 .
\]
For \(j\ge4\) separate the endpoints and bound the remaining terms by \(\binom j2^{-1/2}\) each, with the first two cases direct. Therefore the \(p\)-fold positive convolution of \(W\) at index \(j\) costs at most \(W_j(4P/D)^{p-1}\). Every nonlinear row involves only lower coefficients at the target order. The total cost of both nonlinear rows is at most
\[
 C_4 W_j\sum_{p\ge2}(C_5)^p(4P/D)^{p-1}=O(D^{-1})W_j ,
\]
using \(C_1\) for shifted inputs and enlarging constants independently of \(D\). Combining the off-diagonal shift term with the nonlinear terms and choosing \(D\) large enough that the resulting factor times \(L_\kappa\) is below one proves \(\|f_j\|\le W_j\) on the boundary. The maximum modulus principle applied to each component gives (1).

**Consequences for variable cutoffs.** Put \(F_{[J]}=\sum_{j\le J} f_j\xi^j\), \(J\ge2\). There is a fixed \(a_*>0\) such that on \(|h|\le\kappa/J,\ |\xi|\le a_*/\sqrt J\) both \(F_{[J]}(\xi)\) and \(F_{[J]}(X_h(\xi))\) are \(O(|\xi|)\), uniformly. In fact \(|X_h|\le2|\xi|\) on these disks after decreasing \(\kappa,a_*\), and successive majorant terms have ratio at most \(2Da_*\) because the next index is at most \(J\). Take \(2Da_*<1/2\). The residual is \(O(J^{-1/2})\) on the boundary and vanishes exactly through degree \(J\). Schwarz applied after removing that zero gives
\[
 \boxed{\displaystyle
 \|\mathcal C_h(F_{[J]}(\xi))+\mathcal B_h(F_{[J]}(X_h(\xi)))\|
 \le C J^{-1/2}\left(\sqrt J\,|\xi|/a_*\right)^{J+1}.}                   \tag{2}
\]
For \(J'\ge J\), on the common disk with \(J'\) in the size restrictions,
\[
 \|F_{[J']}(\xi)-F_{[J]}(\xi)\|
 \le 2P|\xi|(D\sqrt{J'}|\xi|)^J .
\]
This follows from summing the majorants with common ratio bound \(D\sqrt{J'}|\xi|\le1/2\). It also gives uniform \(O_p(|\xi|^{p+1})\) differences after any fixed retained prefix \(p\) by bounding the first omitted term with \(W_{p+1}\) before summing. The constant in these estimates never requires a common disk in \(h\) for all \(j\).

For instance, at indices \(x\) with \(|\xi|^2\le C_6/x\) and \(|h|x\le c_6\), taking \(J=\lfloor\delta x\rfloor\) for sufficiently small \(\delta\) makes the ratio in (2) at most \(1/2\) and ensures \(|h|J\le\kappa\). The change of degree from \(x\) to \(x+1\) is then exponentially small in \(x\), also after the one-step substitution on a slightly smaller disk. For positive \(h\) with \(|\xi|^2\le C_6 T(x)\), \(T(x)=h/(e^{hx}-1)\), the fixed terminal degree \(J\) gives additional decay as \(x\) increases. In particular, for \(x\ge x_0>0\),
\[
 T(x)/T(x_0)\le\min\left(e^{-h(x-x_0)},x_0/x\right)
\]
by the defining formula and monotonicity of \((e^v-1)/v\). These bounds concern local defects. Additional transfer estimates are required to control the physical solution.

## V. The remaining convergence question

Use the exact normalization of Part IV. With the same physical selection on the real ray put \(\Omega_*(h)\) for the fold in this gauge, so
\[
 R_\epsilon=\ell_*(h)\,h^{b(h)} e^{-h\Omega_*(h)/2}.
\]
The fixed-order versions follow by using \(\ell_m,b_m\) from O. The translation between those normalizations is \(2\log(\ell_*/\ell_m)/h+2(b-b_m)\log h/h\), hence \(O_m(h^{m-2}(1+|\log h|))\). Therefore the exact fold inherits a formal expansion to arbitrary fixed order in \(h\), by choosing \(m\) sufficiently large for each order. If \(\widehat\Omega_*\) denotes that formal expansion, the nonlogarithmic coefficients satisfy the formal identity
\[
 \sum_{n\ge1} B_n\epsilon^n
   =\log(\ell_*/\ell)+b(h)\log(h/\epsilon)
       -\tfrac12 h\,\widehat\Omega_*(h),\qquad h=-\log(1-\epsilon).
\]
The first two terms are analytic at the origin and the parameter change is locally invertible. Thus convergence of the \(B_n\) series is equivalent to convergence of the **formal** fold series. Even a convergent series would not by itself imply equality with the actual fold on positive mesh, because an exponentially small flat difference is possible. The shrinking disks in (1) allow factorial growth of mesh derivatives. They provide no proof of divergence either.
