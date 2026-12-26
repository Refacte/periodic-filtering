# Theorem 97 and the infinite tail

References count blank lines in [Alternation104.tex](../paper/Alternation104.tex) (T), [Signs104.md](Signs104.md) (S), [signs104.py](../computations/signs104.py) (P) and [reverse104.py](../computations/reverse104.py) (R). The independent test here is [wiener105.py](../computations/wiener105.py) (W), with [its transcript](../computations/wiener105.log). The cycle identity of Theorem 96 and its connection to the physical logarithmic coefficients are the input to this audit.

**Verdict.** The infinite certificate survives. The use of a whole algebra of coefficients, exact divisibility on even series and a fixed inverse all matter. A check on individual scalar arguments or a numerical inverse recomputed separately at each argument would leave a gap. Part IV gives a separate calculation with integer bounds, direct residual equations and a larger disk. It proves
\[
 \sum_{k\ge0}|b_k|\left(\frac{17689}{16384}\right)^k<2.201 .
\]
Its uniform prefix uncertainty is below \(5.85\cdot10^{-21}\). The disk bound is for the transformed function \(\mathcal D(u)\). It does not change the physical interval of rates, or supply a convergence proof for the \(B_n\).

## I. The scalar reduction and the claimed singularity

**T87–107, S7–17, S48–52, P7–30 and P41–62.** With \(C,B\) the two derivatives, expansion of the determinant gives
\[
 \det(C-\mu B)/\det C=1-q\mu+r\mu^2,\qquad
 q=\operatorname{tr}(C\operatorname{adj}B)/\det C.
\]
At unit width and zero center the common exponential factor is one. P28 correctly negates the trace of the signed numerator. This \(q\) equals \(1+r-\det(C-B)/\det C\). The smaller positive root is the expression used in P29. P41–55 encloses the stationary point using opposite endpoint signs and the second derivative over the entire interval. The quadratic coefficient of the Taylor series equals **half** that derivative. P52 therefore gives \(\zeta''<-.78\). P56–62 returns a midpoint after a sign bracket on \(\tanh(2c)-c\). The radius is restored at P309. The root selected is the positive root because this interval is positive and the function is strictly concave on the positive axis. Only the local simplicity of the rate at \(c\) and the stationary equations at \(p\) are required. A global choice of the inverse of \(\zeta\) would require additional justification.

**T109–141.** Write \(x=Z/R\), \(u=x/(2-u)\). Lagrange inversion gives \(c_{n,k}=n^{-1}[v^{n-k}](2-v)^{-n}\), with exactly the factor \(2^{k-2n}\) in T122. Dividing by \(c_{n,1}=c_n\) leaves \(q_{n,1}=1\). The ratio in T126 has denominator \(2n-k-1>0\) for \(k<n\), equals one for \(k=1\) and is smaller thereafter. At \(n=1\) the weight is one and the next weight zero. Since \(\beta(Z)=1/2-\sum(-1)^n A_n Z^n\), the sign in T130 is negative in front of the \(k b_k\). The \(q_{n,k}-q_{n,k+1}\) form a probability vector, including its final entry. The strict lower bound on the prefixes gives the signs.

Each fixed \(q_{n,k}\to1\) by its finite product. The weighted coefficient norm implies \(\sum k|b_k|<\infty\), so the limit is \(S=-\mathcal D'(1)\). The binomial formula gives \(c_n\sim(2\sqrt\pi\,n^{3/2})^{-1}\). On the closed unit disk \(|u|\le1\) since its nonnegative coefficients sum to one by the radial limit. Every boundary point other than 1 has a regular continuation of the indicated square root, and its value remains strictly inside the larger \(u\)-disk. At 1 the expansion starts with \(\mathcal D(1)+S\sqrt{1-x}\). Positivity prevents cancellation. These steps justify both the exact radius and uniqueness of the boundary singularity. In the \(\epsilon\) variable the singularity is at \(-R\).

**T143–151 and T227–230, S124–135, P322–338.** For any one representative of the output balls with total error \(e\) in the series norm, the loss in every prefix is at most \(e/(\eta-1)\) by \(k(\eta-1)\le\eta^k\). P328 undoes the scaling by \(\eta^k\). The retained even powers have indices 0 to 878, so the polynomial prefix at 439 stays unchanged for all larger indices. This proves a single uniform inequality, also for the limit. The comparison for \(m=4\) is strict below .018 and all others are above .03. The decimal approximations in T148 are correctly rounded. The moment bound follows by extracting the single term of degree \(p\) in \((1+(\eta-1))^{k+p}\), combined with \(k^p\le p!\binom{k+p}{p}\).

## II. Numerical algebra and hidden zero constraints

**T155–163, S21–36, P107–154.** The algebra is the unilateral absolutely summable coefficient algebra. Multiplication is full convolution. In P112–114 the discarded norm is taken from the full product, and P133 adds \(e(\|q\|+f)+\|p\|f\), counting the mixed error exactly once. Arithmetic on retained ball coefficients must have the inclusion property, as assumed. The norm error permits corrections in every degree. It is not confined to the omitted suffix.

For exponentiation let \(a\) be the point proposal and \(p\) any allowed polynomial. Variation of constants along \(vt\), \(0\le v\le1\), gives the propagator \(\exp(p(t)-p(vt))\), bounded in norm by \(\exp(\sum_{j\ge1}|p_j|)\) since \(0\le1-v^j\le1\). Thus P142 needs the full derivative residual and the constant error. Both are present. P144 adds the input error by integration on the segment between the finite polynomial and the true series. No derivative of an arbitrary norm error occurs. P145–150 only uses a proposed reciprocal to evaluate a full residual. If that residual is below one, the convergent geometric series justifies the stated error. The pointwise formal inversion by itself would be insufficient.

**T165–171, S38–42, P155–168.** Let \(s=\lambda t,\ u=s^2,\ \eta=\lambda^2>1\). The norm of dropping \(d\) coefficients and dividing by \(\lambda^d\) is at most \(\lambda^{-d}\). For an even series \(f\) the backward series \(a_i=\sum_{j\ge1} f_{i+2j}/\eta^j\) has norm at most \(\|f\|/(\eta-1)\) and satisfies
\[
 (u-1)a=f-f|_{u=1}.
\]
This is an identity on every even input. It explains why P195 is a legitimate way to obtain a proposal even before proving divisibility. To use the operation as actual division in P198–199 requires the exact zero conditions below. Two divisions require a zero of order at least two. The first quotient vanishes at one, possibly to higher order as well. For P163–168 the residual of the proposed logarithm is integrated and the inverse of \(1+Z\) costs at most \(1/(1-\|Z\|)\). The stated denominator is positive by P165. Both the constant error and the input error are present.

**T173–174, S44, P198–205, P216–225, P235–241.** The trial balls are taken in the even subalgebra. At the exact central proposal take \(L=F'(x_0)^{-1}\). This inverse is an even multiplier or a matrix of even multipliers. Its existence follows from the reciprocal test applied to the scalar or determinant. The calculation encloses that one \(L\) and allows the second factor \(F'(x)\) to range over the whole ball. A product bound encloses any independent choices from the factors, even if both came from the same interval object. In particular the off-diagonal expressions in P220–221 bound the differences of two separately evaluated products. Algebraically replacing those differences by zero would lose the fixed-inverse guarantee. The actual tests use the row sums and verify both residual and derivative bounds. These imply a contraction with displacement less than .51 of the trial radius and a unique zero in the ball.

**T178–186, S54–58, P169–205.** The determinant and its partial derivative in the rate hold \(\mu\) fixed. The factors \(1+r\mu\), \((\alpha\cosh\alpha-\sinh\alpha)'=\alpha\sinh\alpha\), \(\chi'=1-\chi^2\), and \(r'=-4r\) give P180–189. For every even trial \(b\), \(\alpha(0)=c\), \(\alpha(1)=p\). At the first point \(F=0\) by the exact critical kernel. At the second \(F=F_\alpha=0\) by the rate identity and stationarity, and \(\mu'(1)=0\) in \(u\). Consequently the two divisions at 1 are exact for the residual. Variation in \(b\) contributes \(u(u-1)\) and leaves the multiplier \(F_\alpha/(u-1)\), again with the required zero. The radius going into the rate is multiplied by \(\|u(u-1)\|\) as required. In this argument \(c,p,R\) have their exact values simultaneously. One cannot infer these exact equalities by choosing arbitrary unrelated points of their interval enclosures. The subsequent interval operations can safely relax that dependence.

## III. The double step and consistency tests

**T188–201, S62–82, P63–83 and P206–225.** From \(w=1+a,\ b=\sinh(\alpha w)/w\) one gets \(b_a=(\alpha\cosh(\alpha w)-b)/w\). For the side residual \(e^{\alpha ka}(\cosh(\alpha w)+(k(1-a)+\ell)b)\), the derivatives of \(k(1-a)\) are \(-k,1-a\). Both exponential derivative terms appear in P75. The minus sign in the reflected argument switches the sign of its contribution to \(H_a\), as in P78. At \(s=0\) the base equilibrium gives \(H=0\) and the vector \((1,\tanh c)\) gives \(H_a=0\). Hence \(H_e=O(s^2)\), \(H_o=O(s^3)\). A variation of \(A\) contributes \(sH_a\) and one of \(K\) contributes \(s^2H_k\). Applying the two projections and divisions yields exactly the four entries in P216. The determinant, both rows of the inverse times the residual, and the matrix norm tests have the right signs. P224 excludes the degenerate cycle.

**T205–215, S84–112, P7–23 and P226–242.** The derivatives here vary the width and center independently. With \(v=2+k(1-a)\), \(y=e^{\alpha ka}\), the matrices have rows \((v,-w),(y C_a,y C_T)\) and \((4-v,w),(-ry F_a,-ry F_T)\). Their determinants satisfy \(\det B=r\det C\). Taking \(-C\operatorname{adj}B/y\) gives the two off-diagonal factors \(4w/y\) and \(ry(C_a F_T-C_T F_a)\). Both are essential. The constant row scaling cancels under a common similarity. Cyclically permuting the derivative product under the trace gives \(T/(r^2D_+D_-)\) and its determinant is \(r^{-2}\). Multiplying the characteristic equation through gives P232. The derivative with \(M=e^{uY}\) cancels the division by \(u\) and gives P235. The critical eigenvalue 1 forces the exact zero for every even trial \(Y\). The second eigenvalue is distinct. The inverse for \(Y\) is checked when computing P242. Equality near zero identifies the analytic continuation in \(u\). There is no need to show that the original forward map is nonsingular everywhere on the disk.

**P32–37, P84–106, P190–196, P302–321.** These floating calculations generate proposals. A lost term in these proposals can defeat the numerical tests, but cannot certify a false root if the subsequent residual and full derivative estimates hold. P317–318 verifies parity after projecting the proposals. The critical and stationary scalars enter the certified stages with their interval radii. The caps for formal calculations do not constrain the full polynomial product used in estimating residuals. The residual and contraction bounds in T218–225 round the [logged numbers](../computations/signs104.log) outwards.

**R12–39.** The inverse test uses \(\beta=1/2-\sum A_i\epsilon^i\). The binomial recurrence multiplying the \(i\)-th factor by \((2k+1-(i-1)/\beta)/i\) is correct. At \(1/2\) its derivative is \(4(i-1)/i\). Since the previous zero-mesh composition has just the linear term, only \(i=k\) needs the derivative of that factor product in R29. R32 checks the available precision. The count is \(2+\cdots+25=324\). This verifies consistency with the raw recurrence, conditional on its earlier analysis.

**R41–77.** The trial polynomials are projected, lifted to weight \((251/250)^2\), and tested again, retaining 455 nonconstant even terms. The comparisons in R59–62 use the independent parametrization \(d=k(1-a^2)\), account for both errors and divide by the scale. There are \(4\cdot61=244\) comparisons. The repeat uses the original algebra routines. The portion P243–300 called at R72 concerns Theorem 98 and is unnecessary for the sign proof. The extra verification below checks the sign separately.

## IV. A second calculation with integer bounds

The new program changes the arithmetic, the exponential test, the scalar system, the form of the cycle equations, the construction of the return matrix, the derivative mechanism and the fixed preconditioners. It still uses the earlier physical equations and the same theorem linking the analytic germ to \(A_n\). Floating computations, including P88–106 and P32–37, only generate candidates. Every acceptance inequality in W uses integer or exact rational bounds. The check assumes exact arithmetic of Python integers, fractions and FLINT integer polynomials. It does not rely on interval inclusion for Arb to certify the inequalities.

**W9–58.** Put \(Q=2^{410}\), \(\lambda=L/H=133/128\), \(\eta=\lambda^2=17689/16384\), and retain powers below 1032. A pair \((P,r)\) represents \((P+E)/Q\) with \(\|E\|_1\le r\) and integer polynomial \(P\). Every positive divisor is checked. The product uses exact polynomial convolution before truncation. Its new scaled radius charges, with upward division by \(Q\),
\[
 (\|P\|+r)r'+r\|P'\|+\|\mathrm{discarded}(PP')\|,
\]
where primes denote the second input. Integer division of retained coefficients costs at most one additional unit per retained coefficient. Scalar division in W56–58 uses the same allowance. The truncation error can subsequently affect any degree.

**W59–94.** The inverse proposal \(a/Q\) is checked by the full residual of \(1-fa/Q\). If this has norm at most \(e/Q<1\), the extra scaled radius is at most \(\|a\|e/(Q-e)\). Exponentiation uses a different argument from T161. Scale the true input by \(2^{-k}\) to norm at most \(1/2048\). Evaluate the degree-32 Taylor polynomial by backward recurrence, charge \(2/(33!\,2048^{33})\) for the omitted part by the term ratio, then square \(k\) times with full error accounting. When dividing backwards by \(u-1\) every rounding step adds less than one scaled unit. The response to such a unit sums to at most \(\eta/(\eta-1)\) over earlier coefficients. Input uncertainty costs \(r/(\eta-1)\). W89 combines both bounds. The same exact zero conditions as in Part II are used.

**W95–162.** Dual arithmetic propagates the product, reciprocal and exponential rules, with a nested derivative for the stationary equations. For functional equations the columns seeded with constant one represent multiplication by the resulting series. This follows since the directional perturbations are even, commute with projection, and the exact zero conditions allow cancellation of the divided factors before multiplying by any such direction. For example, in the cycle equations the unit seed for \(A\) contributes \(sH_a\), whose projected parts have the required zeros. The divided derivative applied to arbitrary even \(\delta A\) is the same unit column times \(\delta A\).

The preconditioner \(M\) is a single integer polynomial matrix divided by \(Q\), projected onto even powers. W153–155 checks evenness, constancy in the scalar tests, and invertibility of this specific matrix. Apply \(M\) to the residual and to the derivative matrix over the whole ball. For radius \(r/Q\) the tested inequalities are
\[
 \|MF(x_0)\|<r/(2Q),\qquad \|I-MF'(x)\|<1/100 .
\]
The segment between two points of the ball stays inside. Integration gives a contraction mapping the ball into itself. Invertibility of \(M\) proves that the fixed point is a zero. The preconditioner projection is worth spelling out. In an exploratory run downward rounding introduced a small odd coefficient into the candidate polynomial preconditioner for the multiplier. A parity test caught it. W152 now projects **before** all tests. This issue is specific to using a rounded polynomial as the actual preconditioner. In edition 104 the true inverse derivative used in the proof is even by uniqueness.

**W163–198.** At the critical point solve \(\tanh(2c)=c\). At the stationary point solve the two simultaneous real equations \(F(p,m)=F_\alpha(p,m)=0\) using the two-by-two determinant at unit width. Each inner ball has radius \(2^{-265}\). A second stationary test of radius \(\lfloor Q/10^8\rfloor/Q\) at the same center proves uniqueness on a box containing the earlier stationary solution, as seen from P53–54 and the [scalar enclosures](../computations/cycle104.log). The inverse of \(F_m\) is tested. Thus \(m>0\), \(r m^2<1\) picks the smaller root and \(R=m^2-1\). The curvature \(-2m F_{\alpha\alpha}/F_m\) is below \(-.78\). W192 checks the stated decimal bound for \(R\).

**W200–260.** W200–208 computes the full current and delayed residuals with exponential arguments \(\alpha(T\pm w)\), retaining both row factors. For the log of \(1+Z\) solve \((\exp(ug)-1-Z)/u=0\) for even \(g\). The quotient is exact for all trials. The solution gives \(\mu=\exp(ug/2)\) and selects the required branch at both real constraints. The same divided rate and cycle tests now use the raw equations and automatic differentiation. The branch check is \(A(0)>1\). For the multiplier form
\[
 T_*=\operatorname{tr}\bigl(\operatorname{adj}(B_+) C_- \operatorname{adj}(B_-) C_+\bigr).
\]
Use the divided polynomial
\[
 \frac{\det C_+\det C_- - T_* e^{uY}+\det B_+\det B_-e^{2uY}}u.
\]
This is the direct return equation. It avoids the conjugation by the common exponential and the reduction \(\det B=r\det C\) in the numerical multiplier calculation. Again only germ identification uses invertibility of the original matrices. W260 forms \(\mathcal D=-g/Y\) using the checked inverse.

The four function balls have scaled integer radii \(\lfloor Q\,10^{-j}\rfloor\) with \(j=59,46,33,22\) respectively. The [record](../computations/wiener105.log) gives upper bounds in units of \(10^{-12}\). Every residual after preconditioning costs less than .003 of its ball radius. Every contraction factor is at most \(10^{-12}\) except on the enlarged scalar uniqueness box, where it is below .000028.

**W261–275.** The test checks evenness of the central polynomial and a weighted norm strictly below 2.201. All 515 polynomial prefixes use exact rational arithmetic. For the returned radius \(r\), the allowance on every prefix, including the limiting sum, is \(rH^2/(Q(L^2-H^2))<5.85\cdot10^{-21}\). The fourth prefix lies between .01799 and .018 and the others between .03 and .479. The same run gives \(|S-.247649466963747584|<10^{-18}\).

From the package root run Python 3.12 with python-flint 0.9.0.

    python -B signs104.py
    python -B reverse104.py
    python -B wiener105.py

The integer proof supplies a second check of the infinite sign criterion. Both proofs still require the underlying mathematics of Theorem 96. The new weighted norm also gives the elementary truncation bound \(2.201\,(|u|/\eta)^{m+1}\) after degree \(m\) for \(|u|\le\eta\) in the transformed coordinates.
