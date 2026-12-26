# The proof for all orders

This is the analytical and computational supplement to [Sections 409–415](../paper/Alternation104.tex). The cycle identification is proved twice in [Finite-review104, Part V](Finite-review104.md) and [Cycle104](Cycle104.md). The sign proof runs in [signs104.py](../computations/signs104.py) with [output](../computations/signs104.log). The [second run](../computations/reverse104.py) changes the scale and polynomial length and includes the [finite inverse checks](../computations/reverse104.log). The principal proof needs only the first run and the analytic identification. It uses the physical recurrence in a neighborhood of the critical parameter.

## 1. Result and logic

Write \(Z=-\epsilon\), \(h=-\log(1+Z)\), and let \(M\) be the double forward multiplier tending to one on the nonconstant small two-cycle. Theorem 96 gives a genuine analytic germ
\[
 \beta(Z)=h/\log M=1/2-\sum_{n\ge1}(-1)^n A_n Z^n .
\]
Here \(A_n\) multiplies \(\epsilon^n\log(1/\epsilon)\) in the **logarithm** of the normalized radius. The sign of the answer depends on using the forward derivative. The other eigenvalue at criticality is \(r^{-2}\). It would give a zero constant in this quotient. Reversing the step reverses the logarithm.

The change of variable \(Z=Ru(2-u)\) regularizes a stationary point in the scalar equation. We obtain a certificate of analyticity on a disk slightly larger than the unit disk in \(u\). The proof is a contraction argument on entire coefficient sequences. No numerical continuation along isolated rays and no prior claim about dominant singularities enter. Write \(\mathcal D(u)=\beta(Ru(2-u))\), with coefficients \(b_k\). The test gives
\[
 .01799< S_m=-\sum_{k=1}^m k b_k <.479\qquad(m\ge1).
\]
The exact Lagrange and prefix calculation in [Cycle104, Part 4](Cycle104.md) gives the alternating signs. Under \(x=Z/R\), \(u=1-\sqrt{1-x}\). The function \(u(x)\) has positive coefficients in every positive degree with sum 1. Thus \(\mathcal D(u(x))\) is regular near every point of \(|x|=1\) other than 1. At 1, the coefficient of \(\sqrt{1-x}\) is \(S=\lim S_m>0\). This proves that \(Z=R\) is the only singularity of the germ on its circle and that the radius is exactly \(R\). The sign-reversed argument means this singularity lies at **negative** \(\epsilon\). The number \(R\) is unrelated to the notation \(R_\epsilon\) for the physical radius.

## 2. The numerical algebra

Put \(\lambda=201/200,\ \eta=\lambda^2,\ s=\lambda t,\ u=s^2\). Use the complete commutative algebra of absolutely summable power series in \(t\), with norm equal to the sum of absolute coefficients. Products have norm at most the product of norms by absolute convolution. On even series this is precisely the weighted norm \(\sum |a_j|\eta^j\) in \(u\). Each unknown in the three solves is even. Use the maximum norm on pairs. A scalar coefficient series acts by multiplication. A matrix of these acts with norm bounded by the largest row sum of the entry norms.

The class T represents a polynomial \(p\) whose coefficients are real intervals, with an additional norm error \(e\ge0\). The latter is allowed in all degrees. Every claimed enclosure applies to a particular true series of the form \(p+E\), where one representative of each coefficient ball is chosen and \(\|E\|\le e\). A polynomial used as an unverified proposal is free to have any point coefficients. The test uses Arb real balls and Arb polynomials, with 1100-bit working precision, and assumes their inclusion properties. The operator bound is taken on the analytic algebra including complex perturbations, even though the central data are real. The extra error bound admits arbitrary complex coefficient errors of that norm.

* Addition and reflection use the triangle inequality and sign changes. Projection onto even or odd coefficients has operator norm at most one. The product of two polynomial parts is computed without truncation before dropping all powers \(t^j\) with \(j\ge N=880\). The error budget is the sum of the discarded norm, \(e(\|q\|+f)\), and \(\|p\| f\), for inputs \((p,e),(q,f)\). All ordinary interval widths of retained polynomial coefficients remain present.
* For inversion use the point polynomial \(a\) formed from a reciprocal proposal. Test \(\delta=\|1-(p+E)a\|<1\). The exact inverse exists and differs from \(a\) by at most \(\|a\|\delta/(1-\delta)\), by the geometric series. The same rule checks the matrix determinant before applying the adjugate.
* For exponentiation form a point polynomial \(a\). Let \(r=a'-p'a\). Integrating the equation for \(a-e^p\) along \(vt\), \(0\le v\le1\), gives a bound
\[
 (\|r\|+|a(0)-e^{p(0)}|)\exp(\|p-p(0)\|).
\]
Indeed the exponent in the propagator is \(p(t)-p(vt)\), with coefficient multiplier \(1-v^j\) in degree \(j>0\). The integration supplies \(t\) of unit norm. Both derivatives here are derivatives of finite polynomials. The change from \(p\) to \(p+E\) costs at most \(e\exp(\|p\|+e)\). There is no differentiation of a norm error.
* For \(Z=z+E\) first check \(b=\|z\|+e<1\). A point proposal \(q\) for \(\log(1+z)\) has derivative residual \((1+z)q'-z'\). Integration, the inverse norm \(1/(1-b)\) and the straight segment from \(z\) to \(Z\) give the error
\[
 \frac{\|(1+z)q'-z'\|+|q(0)-\log(1+z(0))|+e}{1-b}.
\]
In particular exponentiating half this logarithm selects the square root with constant one.

**The divisions that would fail without exact constraints.** The operation cut drops the first \(d\) coefficients and divides the remainder after shifting by \(\lambda^d\). Its norm is at most \(\lambda^{-d}\). It implements exact division by \(s^d\) when those coefficients vanish. The operation div uses, for coefficients \(c_i\) in \(t\),
\[
 a_i=\sum_{j\ge1}\eta^{-j}c_{i+2j}.
\]
It has norm at most \(1/(\eta-1)\) by summing the geometric series. For even input this gives \((u-1)a=c\) in positive degrees. At zero the relation holds exactly when \(c\) vanishes at \(u=1\). For a double zero one applies it twice. The first quotient has a simple zero since the disk contains 1 in its interior. When forming an arbitrary trial polynomial the same bounded projection can be used without asserting a zero. In particular the first call in solvez only proposes the central coefficients.

**Fixed inverse.** At each stage let \(x_0\) be the exact proposal, with the previous stages held at their true solutions. Use \(L=F'(x_0)^{-1}\) as a fixed preconditioner. The interval algebra encloses \(F'(x)\) throughout the ball, including at \(x_0\), and its interval inverse encloses \(L\). Products with an independently evaluated factor therefore enclose \(LF'(x)\) for this same fixed \(L\). Concretely, each arithmetic result is an interval polynomial and a norm radius, and the product rule works for any two members of the respective enclosures, even when computed from the same object. This is essential for testing \(I-LF'(x)\). Merely testing a pointwise inverse times its own Jacobian would say nothing about contraction. In every solve below the residual costs less than half the trial radius after applying \(L\), and the derivative of \(x-LF(x)\) costs less than .01 throughout. The map is a contraction into the ball. Since \(L\) is invertible its fixed point solves the equation. The estimates hold with the prior solution errors carried forward. The Taylor and Newton operations in trial and mult are used only for proposals. In particular a finite series reversion or a midpoint step never certifies a discarded series tail.

## 3. Critical scalars and rate equation

Use \(x=\alpha,\ c=\alpha_c,\ p=\alpha_*\) in this part. Put \(\chi=\tanh x,\ r=e^{-4x}\). The matrix entries and their determinants are in [Cycle104, Part 1](Cycle104.md). At unit width and zero center, let \(F(x,\mu)=\det(C-\mu B)\). Since \(\det B=r\det C\), its quotient by \(\det C\) is \(1-q\mu+r\mu^2\), with
\[
 q=1+r-\det(C-B)/\det C.
\]
Equivalently \(q=-\operatorname{tr}(-C\operatorname{adj}B)/\det C\). The smaller positive root at the two real tests has \(\mu=2/(q+\sqrt{q^2-4r})\). The program evaluates \(\zeta(x)=\mu^2-1\) from this formula. The two real tests refer to neighborhoods of \(c\) and \(p\). The critical identity \(F(c,1)=0\) follows from \(\tanh(2c)=c\). The Newton proposals are checked by strict endpoint signs within dyadic offsets \(2^{-250}\). At \(p\) the signs are for \(\zeta'\), with half the second derivative below \(-.39\) on the whole enclosing ball. Arb series of precision three suffice for this. Thus \(R=\zeta(p)\) and \(F_x(p,\sqrt{1+R})=0\), by differentiating the root identity. The test uses a separate real interval for \(R\).

The unknown \(b\) is the even correction in
\[
 x=c+(p-c)u+u(u-1)b,\quad \mu=\sqrt{1+Ru(2-u)}.
\]
Test the function \(F(x,\mu)/[u(u-1)^2]\). The two real constraints force the zero at zero and the zero at one. Differentiation in \(u\) at one gives another zero since \(F_x=\mu'=0\) there. The derivative in \(b\) acts by multiplication by \(F_x/(u-1)\). This division is also exact throughout the trial ball. The function scalar evaluates the determinant and its partial derivative, using \(d=x\cosh x-\sinh x,\ d'=x\sinh x,\ \chi'=1-\chi^2,\ r'=-4r\). The scaled radius \(10^{-51}\) is in \(b\), so the error for \(x\) includes the factor \(\|u(u-1)\|\). The physical rate at zero is locally unique by the earlier simple root. No global inverse of \(\zeta\) has been assumed.

## 4. The cycle ball and multiplier ball

Write \(a=sA,\ k=\tanh c+uK,\ w=1+a\). The two widths are \(1\pm a\), the two centers \(\chi-k\pm ka\). The \(K\) in this section is a local unknown, unrelated to the constant in Theorem 94. Near zero, \(k\) is equivalent to the parameter \(d=k(1-a^2)\) of the separate calculation in Cycle104. For \(\ell=\pm2\) write
\[
 E=\cosh(xw),\quad b=\sinh(xw)/w,\quad v=k(1-a)+2,\quad
 f_\ell=e^{xka}(E+(v-2+\ell)b).
\]
The common exponential \(e^{x(\chi-k)}\) cancels. Evaluate \(H=f_{-2}(a,k)-r f_2(-a,k)\) with \(x,k\) even. Reflection in \(t\) implements \(a\mapsto-a\). For \(d=(xE-b)/w,\ h_\ell=E+(v-2+\ell)b\), differentiation gives
\[
 \begin{aligned}
 (f_\ell)_a&=e^{xka}(xwb-kb+(v-2+\ell)d+xk h_\ell),\\
 (f_\ell)_k&=e^{xka}((1-a)b+xa h_\ell).
 \end{aligned}
\]
In \(H_a\) the reflected term occurs with a plus sign. Write \(e,o\) for the even and odd projections. The residual and Jacobian are
\[
 (H_e/u,H_o/s^3),\qquad
 \begin{pmatrix}
 (H_a)_o/s &(H_k)_e\\
 (H_a)_e/u &(H_k)_o/s
 \end{pmatrix}.
\]
Indeed \(H(0)=0\) at the base equilibrium. Varying \(a\) there gives the critical pencil at \(-1\) acting on \((1,\tanh c)\), so \(H_a(0)=0\) and the linear odd coefficient vanishes for every trial. This proves all required zero orders, including those of the derivative. Apply the two-by-two inverse test to this matrix. The unknowns \(A,K\) have radius \(10^{-35}\), so the input errors are multiplied by \(\lambda,\eta\) respectively. The extra check \([t]a>1\) excludes the constant cycle. These identities identify the solution with the nontrivial cycle germ of Theorem 96.

**Which matrices the code uses.** For the point with width \(w\) put \(c_-=E+(v-4)b,\ f=E+vb,\ y=e^{xka}\). Use the four entries
\[
 C_a=xwb+(v-4)d,\quad C_T=xc_--b,\qquad
 F_a=xwb+vd,\quad F_T=xf-b.
\]
These are partial derivatives of the original residual blocks with respect to independent inputs, after removing the exponential factor. They are distinct from derivatives of the cycle parametrization. With the common second-row factor \(e^{x(\chi-k)}\) removed, the two matrices are
\[
 C=\begin{pmatrix}v&-w\\y C_a&y C_T\end{pmatrix},
 \qquad B=\begin{pmatrix}4-v&w\\-ry F_a&-ry F_T\end{pmatrix}.
\]
So \(\det C=yD,\ D=v C_T+w C_a\), and \(\det B=r yD\) by \(wd=xE-b\). The code data returns
\[
 N=-C\operatorname{adj}(B)/y=
 \begin{pmatrix}
 r(v F_T+w F_a)&4w/y\\
 ry(C_a F_T-C_T F_a)&w C_a-(4-v)C_T
 \end{pmatrix},\quad D .
\]
The row scaling conjugates both products by the same matrix. The factors \(y\) and \(1/y\) in the off-diagonal slots may **not** be dropped since \(y\) changes between points. The two forward derivatives are \(-B_\mp^{-1}C_\pm\). Cyclic permutation in the trace gives \(T/(r^2 D_+D_-)\) with \(T=\operatorname{tr}(N_+ N_-)\). Their double determinant is \(r^{-2}\). These identities need inverses only near zero.

For an even unknown \(Y\), use \(M=e^{uY}\) and solve
\[
 \frac{D_+D_-(1+r^2M^2)-TM}{u}=0.
\]
Every trial has a zero numerator at the origin since \(M(0)=1\) and the critical characteristic equation has this root. The derivative multiplier is \((2D_+D_- r^2M-T)M\). The ball radius in \(Y\) is \(10^{-24}\). At the origin the two eigenvalues are distinct, so this solve is for the correct eigenvalue. Since \(uY\) has zero constant it supplies the local logarithm. Finally
\[
 \mathcal D=-\frac{\log(1+Z)/u}{Y}.
\]
The code checks the inverse of \(Y\) in the full algebra. Clearing the characteristic denominator earlier is legitimate because equality with the germ is the only identification required. The resulting analytic function in \(u\) is already a continuation of that germ.

## 5. The end of the infinite check

The [recorded test](../computations/signs104.log) gives the following bounds. They are rounded outward.

| Unknown | Ball | Upper bound for the preconditioned residual | Upper bound for derivative norm after subtraction from the identity |
|---|---:|---:|---:|
| Rate correction | \(10^{-51}\) | \(2\cdot10^{-58}\) | \(5\cdot10^{-42}\) |
| Two cycle corrections | \(10^{-35}\) | \(4\cdot10^{-45}\) | \(2\cdot10^{-27}\) |
| Divided multiplier logarithm | \(10^{-24}\) | \(2\cdot10^{-27}\) | \(5\cdot10^{-23}\) |

For the last polynomial \(p\) with error \(e\), take \(v_k=p_{2k}\eta^{-k}\) for \(0\le k\le439\), then zero. There is one representative within the retained intervals for which \(\sum |b_k-v_k|\eta^k\le e\). The printed prefix intervals use the polynomial alone, then the tests charge \(e/(\eta-1)<3.14\cdot10^{-22}\) uniformly, since \(k(\eta-1)\le\eta^k\). This controls **every** prefix, including all those past 439 where the polynomial prefix is constant. The same bound controls the infinite limit. In particular
\[
 S=0.247649466963747584\ \text{within }10^{-18},
 \qquad S/(2\sqrt\pi)=0.069860624816050289\ \text{within }10^{-18}.
\]
The least prefix occurs at four. The verifier tests this prefix below .018 and every other prefix above .03, with the uniform allowance.

For moment bounds, if \(p\) is a positive integer,
\[
 k^p\le p!\binom{k+p}p\le p!\eta^{k+p}(\eta-1)^{-p}.
\]
The second inequality is the single term of the binomial theorem in \((1+(\eta-1))^{k+p}\). Thus a moment of degree \(p\) costs at most \(p!(\eta/(\eta-1))^p e\). In computations with a finite list of individual coefficients we use the larger independent intervals \(v_k\pm e/\eta^k\). The full moment allowance, which exploits the joint norm, is used only with the original polynomial balls.

## 6. Sharp constants and the last changes of direction

Put \(c_n=[x^n](1-\sqrt{1-x})\), with \(q_{n,k}=[x^n]u(x)^k/(k c_n)\) for \(1\le k\le n\) and zero for \(k>n\). Thus \(q_{n,1}=1\). The normalized quantity \(V_n=R^n(-1)^n A_n/c_n\) is the weighted sum of \(-k b_k\) against \(q_{n,k}\). To track its changes it is useful to transfer a third derivative. For \(3\le k\le n\) the factorial formula gives
\[
 \frac{q_{n+1,k}}{q_{n,k}}=
 \frac{(2n-k)(2n-k+1)}{2(n-k+1)(2n-1)},\qquad
 \frac{q_{n-1,k-2}}{q_{n,k}}=\frac{2n-3}{2(n-k+1)} .
\]
Subtracting one in the first identity gives numerator \((k-1)(k-2)\). At \(k=n+1\) the ratio \(q_{n+1,n+1}/q_{n-1,n-1}=n(n-1)/((2n-3)(2n-1))\) gives the same difference identity. The first two weights stay equal to 1 for \(n\ge2\). Consequently
\[
 (2n-3)(2n-1)(V_{n+1}-V_n)=D_n=\sum_{j=1}^{n-1} d_j q_{n-1,j},
 \qquad d_j=-j(j+1)(j+2)b_{j+2}.
\]
Write \(D=\sum d_j=-\mathcal D'''(1)\). The code evaluates \(V_1,\ldots,V_{11}\) directly and the last sum for \(2\le n\le137\). In particular \(D_n\) has sign \((-1)^n\) through 9, starting at 2, with \(V_2<V_1\) separately. It checks \(.021<D_n<.034\) starting at 10 and \(n|D_n-D|<.011\) starting at 12 in this finite range.

**All larger indices.** Put \(L=136,\ m=n-1=L+x\). For the first \(L\) summands form \(P,Q\) in descending order, starting with \(P=d_L,\ Q=1\). At index \(j=L-1,\ldots,1\) replace
\[
 Q\gets (2m-j-1)Q,\qquad P\gets 2(m-j)P+d_j Q
\]
using the updated denominator. This is Horner evaluation with \(q_{m,j+1}/q_{m,j}=2(m-j)/(2m-j-1)\). All coefficients of \(Q\) are positive. The top degree in \(P-Q\sum_{j\le L}d_j\) cancels identically because both linear factors have leading coefficient 2. The program drops that exact zero after a consistency test. Multiplication by \(L+1+x\) leaves degree at most \(L-1\). Each absolute coefficient is checked below .009 times the corresponding coefficient of \(Q\), giving the bound for every \(x\ge0\). No sampling of an unbounded interval is used.

For \(1\le j\le m\), the elementary inequality \(1-\prod(1-a_i)\le\sum a_i\) for \(0\le a_i\le1\) gives
\[
 n(1-q_{m,j})\le(m+1)\sum_{i<j}\frac{i-1}{2m-i-1}
 \le (j+2)^2 .
\]
The same last bound holds for \(j>m\). The omitted part of \(n(D_n-D)\) therefore costs at most \(\sum_{k>L+2}k^5|b_k|\), below .0001 including the fifth moment allowance. The recorded bound is below \(1.87\cdot10^{-6}\). Together with \(.0245<D<.0246\) this proves the two required inequalities on the remaining half-line. Summing the first differences by partial fractions yields, for \(n\ge12\),
\[
 \left|S-V_n-\frac D{2(2n-3)}\right|
 \le\frac{.011}{2n(2n-3)}.
\]
In particular the two sharp factors in \(|A_n|/(c_n R^{-n})\) are \(V_2\) and \(V_1\), attained only at those indices by the finite comparisons and monotonicity after 10. The test for log-convexity of \(|A_n|\) uses
\[
 n(2n-1)V_{n-1}V_{n+1}-(n+1)(2n-3)V_n^2 .
\]
The difference of the two prefactors is 3. The sign is negative exactly at \(n=3,5\) in the range 2 through 10. For \(n\ge11\) the upper bound on \(D_{n-1}\) and \(V_{n-1}>.24\) give the strict inequality of Section 415. The limiting consecutive ratio is \(1/R\).

## 7. How to reproduce and challenge the proof

Run the following in the package root, using Python 3.12 and python-flint 0.9.0.

    python -B rawlog103.py
    python -B cycle104.py
    python -B signs104.py
    python -B reverse104.py

The last program checks 324 vanishing coefficients via the triangular inverse in [Finite-review104, Part IV](Finite-review104.md), using the cycle values for the logarithms with the raw physical series. It differentiates the inverse coefficient recursion over exact rational numbers and recovers the 24 pivots. It then repeats the algebra test with \(\lambda=251/250,\ N=912\), giving 455 prefixes with unlimited continuation. It checks all 244 inclusions for the coefficients of \(\alpha,a^2,k(1-a^2),\mathcal D\) through order 60 from the separate formal solution. This second run uses the same norm routines. The formal solution and the inverse extraction do not require the infinite algebra test. None of the finite computations alone establish alternation.

The convergence disk established here applies to the sum of the logarithmic coefficients. It gives no bound for the full error at prescribed positive mesh, no convergence assertion for the \(B_n\), and no extension by itself of the earlier test on the physical bank parameter.
