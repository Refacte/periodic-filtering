# The logarithmic coefficients from a small two-cycle

This supplement proves the finite calculations behind [cycle104.py](../computations/cycle104.py) and its [transcript](../computations/cycle104.log). The generating function germ here concerns only the coefficients multiplying \(L\) in the logarithm of the normalized radius. No convergence of the nonlogarithmic coefficients is inferred.

## 1. Which multiplier to take

Write \(Z=\mu^2-1=-\epsilon\), \(h=-\log(1+Z)\), \(\chi=\tanh\alpha\), \(r=e^{-4\alpha}\). In the two [current and delayed equations](Infinity100.md) use width \(p=1+a\) and center \(t\). Let \(C(p,t),B(p,t)\) be the current and delayed derivative matrices, in each case multiplying the second row by \(\alpha^2\). With \(g=\cosh(\alpha p), b=\sinh(\alpha p)/p,\ j=(\alpha g-b)/p\), [the code](../computations/cycle104.py) evaluates
\[
 C+xB=
 \begin{pmatrix}
 2(1+x)+(1-x)(\chi-t)&p(x-1)\\
 e^{\alpha t}\{(1-rx)(\alpha bp+(2+\chi-t)j)-4j\}
 &e^{\alpha t}\{(1-rx)(\alpha g+(2+\chi-t)\alpha b-b)-4\alpha b\}
 \end{pmatrix}.
\]
Expansion gives
\[
 e^{-\alpha t}\det C=2(\chi-t)(\alpha g-b)
       +\alpha b\big((\chi-t)^2-4+p^2\big),\qquad
 \det B=r\det C.
\]
Use the matrices at \(p=1,t=0\) for
\[
 q=1+r-\det(C-B)/\det C,\qquad
 \zeta(\alpha)=\frac4{(q+\sqrt{q^2-4r})^2}-1.
\]
Indeed \(\det(C+xB)/\det C=1+qx+rx^2\), and \(x=-\mu\) uses the smaller positive \(\mu\). At \(\alpha_0=\tanh(2\alpha_0)>0\), \(C-B\) annihilates \((1,\chi)^t\). Its second row on that vector at a general rate equals \((1+r)b(1-\chi^2)(\tanh(2\alpha)-\alpha)\). Thus \(\zeta(\alpha_0)=0\) exactly. The check \(\zeta'(\alpha_0)>0\) permits local inversion of \(Z=\zeta(\alpha)\).

At a pair exchanged by the equations, adding the two first rows gives \(p_++p_-=2\), and subtracting gives \(p_+(\chi-t_+)=p_-(\chi-t_-)\). Write
\[
 p_\pm=1\pm w,\qquad t_\pm=\chi-d/p_\pm,\qquad v=w^2 .
\]
The constant subtracted in the second equation vanishes in the sum, by \(\tanh(2\alpha)(1+\chi^2)=2\chi\). On cancelling the common \(e^{\alpha\chi}\), the two residuals are \(f(w),f(-w)\) with
\[
 f(w)=e^{-\alpha d/p_+}
 \left(g_++(d/p_+-2)b_+\right)
 -r e^{-\alpha d/p_-}
 \left(g_-+(d/p_-+2)b_-\right).
\]
Use the regular system
\[
 E(v,d)=\tfrac12(f(w)+f(-w))=0,\qquad
 O(v,d)=\tfrac1{2w}(f(w)-f(-w))=0 .
\]
The suppressed rate argument varies with \(Z\). Both functions are analytic in \(v,d\) near \((0,\tanh\alpha_0)\). The zero constant of \(E\) follows by substitution and that of \(O\) follows by the kernel identity at onset. The Jacobian in these two variables is nonsingular by the finite test in Section 3 below. This gives an analytic branch. The simple zero of \(v\) and its orientation follow from the same test.

For a current variation define \(P_\pm=C_\pm B_\pm^{-1}\). Propagating from the plus state to the minus state multiplies a variation by \(-B_-^{-1}C_+\). The full return is \(B_+^{-1}C_- B_-^{-1}C_+\), conjugate to \(P_-P_+\). The placement of \(B_-\) here matters. The determinant is \(D=r^{-2}\) and the trace is \(T=\operatorname{tr}(P_-P_+)\). Both are analytic in \(Z\), since reversal of \(w\) preserves the trace. At zero the eigenvalues are \(1,r^{-2}\). The eigenvalue continuing 1 is
\[
 M=\frac{2D}{T+\sqrt{T^2-4D}}.
\]

## 2. Why the analytic germ represents the formal logarithms

We give the order bookkeeping since a finite polynomial chart does not generally satisfy the shift equation to infinite order. Take \(m\) as large as needed in the [finite construction](Orders103.md), and put \(\eta^2=-h\). For \(\xi=\pm\eta\), (2) of [Chart102](Chart102.md) gives
\[
 X(\xi)=-\xi,\qquad
 X'(\xi)=-\exp\{h/(1+h\sigma_m(h))\}.
\]
Indeed \(d_0=1\) at that point and \(d_0'=2\xi D_{\rm shift}\), where \(1+hD_{\rm shift}=\exp\{h/(1+h\sigma_m(h))\}\). All quantities below are local at zero. This substitution only uses analytic finite polynomials and their defects.

Evaluate the chart at \(\eta,-\eta\). The undifferentiated equations hold to \(O(\eta^{2m+1})\) and their derivatives in \(\xi\) at fixed mesh to \(O(\eta^{2m})\), by the analytic defect factor \(\xi^{2m+1}\). The two widths sum to \(2+O(\eta^{2m+1})\), and the two values \(p_\pm(\chi-t_\pm)\) differ by \(O(\eta^{2m+1})\). Use the half-width difference for \(w\) and the average of those two values for \(d\). The changes in the two states cost \(O(\eta^{2m+1})\) and \(w\) is a nonzero constant times \(\eta\) at leading order by the kernel. Thus \(E,O\) have residuals \(O(\eta^{2m})\), accounting for the division by \(w\). Invertibility gives \(v,d\) within \(O(\eta^{2m})\) of the exact analytic solutions. In particular the **trace**, analytic in \(v,d\), has error \(O(\eta^{2m})\). This avoids taking a square root of a small uncertain width square.

For the chart pair before these changes, differentiating its two equations and multiplying the two linear transfers gives an approximate eigenvector of the return matrix, the chart derivative at \(\eta\), with residual \(O(\eta^{2m})\) at the trial eigenvalue \(\exp(2h/(1+h\sigma_m(h)))\). That vector has nonzero limiting center component. Multiplication by the bounded adjugate of the shifted matrix therefore shows the characteristic polynomial at the trial eigenvalue is \(O(\eta^{2m})\). Its two roots remain separated. By the preceding trace estimate and the determinant identity,
\[
 M=\exp\{2h/(1+h\sigma_m(h))\}+O(h^m).
\]
Consequently \(\log M=2h+O(h^2)\) and the holomorphic quotient at zero satisfies
\[
 \beta(Z)=\frac{-\log(1+Z)}{\log M}
        =\frac{1+h\sigma_m(h)}2+O(h^{m-1}).
\]
At each fixed order choose \(m\) before extracting coefficients. Equation (3) in Orders103 gives
\[
 \frac12-\beta(Z)=\sum_{n\ge1}(-1)^n A_n Z^n
\]
as a convergent germ. This argument makes no exchange of orders with an infinite chart.

## 3. Verified coefficients and their indexing

The program uses Python 3.12 and python-flint 0.9.0 with inclusion arithmetic for balls and truncated series. It sets 500 decimal digits at \(N=60\). The two Newton searches in 'bracket' only locate trial intervals. Opposite endpoint signs and the strict derivative sign on the full returned interval certify each root, first for \(\tanh(2\alpha)-\alpha\) and then for \(\zeta'(\alpha)\) near \(1.52447828\). The latter test obtains the derivative and second derivative by series substitution at degrees 1 and 2, multiplying the second coefficient by 2. This gives a local maximum \(\alpha_*\) and
\[
 R=\zeta(\alpha_*)=0.20289511837802831322795611788963\ldots .
\]
This \(R\) is a change-of-variable constant. The local test alone asserts neither the absence of closer singularities nor a global inverse. It is distinct from the physical radius \(R_\epsilon\).

Use \(Z=R u(2-u)\) and \(u=s^2\). Revert \(\zeta(\alpha_0+s)\) at zero, substituting \(Z\) for its argument. The line setting the constant to zero is justified by the exact kernel identity in Section 1. Let \(d_0=\tanh\alpha_0\). The functions \(E,O\) have zero constants. Their first \(u\) coefficients for trial \(w=b_1s,\ d=d_0+D_1u\) are affine in \(b_1^2,D_1\), with linear part their Jacobian in \(v,d\). One reads these two coefficients from \([s^2]f\) and \([s^3]f/b_1\). Taking trials \((b_1,D_1)=(1,0),(1,1),(2,0)\) gives the columns by differencing and dividing the first column by \(4-1=3\). In 'generate' the matrix is \(\bigl(\begin{smallmatrix}p&q\\t&h\end{smallmatrix}\bigr)\), using local variable names, and its determinant \(L\) is checked away from zero. Solving gives \(W=[u]v>0\), so fix \([s]w=\sqrt W>0\).

For order \(j\ge2\), prior rows vanish exactly by induction. The trial residuals in \(E,O\) are therefore \([s^{2j}]f\) and \([s^{2j+1}]f/[s]w\), with the latter notation meaning division by the linear coefficient of \(w\). Adding a degree \(2j-1\) term in \(w\) changes \([u^j]v\) by \(2\sqrt W\) times that new coefficient, and every lower coefficient stays fixed. The same two-column solve thus suffices. Through \(j=N+1\) one needs the terms through \(s^{2N+3}\), hence precision \(2N+4\). The routine 'op' flips the sign of \(s\), which interchanges the states. Re-evaluation checks all retained cycle equations and the characteristic equation of \(M\). The routine 'strip' removes precisely two powers of \(s\) from each logarithm, justified by their evenness and exact zero constants. The denominator after this removal is a unit. The degree \(2N\) coefficient of the quotient is consequently available.

The function 'generate' returns the scalars 'alpha0', 'astar', 'R' and degree \(0,\ldots,N\) lists 'a', 'w2', 'd', 'M', 'beta' for \(\alpha,v,d,M,\beta\) in \(u\), all with internal ball radii below \(10^{-70}\) for the checked run. The narrower precision of printed numbers is deliberate. Checks that residual balls contain zero test the implementation. Exact identities and invertible recurrences justify extracting the coefficients.

## 4. A prefix test for all signs

Write \(b_k=[u^k]\beta(Ru(2-u))\), \(S_m=-\sum_{k=1}^m k b_k\). With \(x=Z/R\), \(u=1-\sqrt{1-x}=x/(2-u)\), Lagrange inversion yields
\[
 [x^n]u^k=\frac{k}{n}\frac{\binom{2n-k-1}{n-k}}{2^{2n-k}}
 \quad(1\le k\le n).
\]
Set \(c_{n,k}=[x^n]u^k/k\) for \(1\le k\le n\), and \(c_{n,n+1}=0\). For \(1\le k<n\),
\[
 \frac{c_{n,k+1}}{c_{n,k}}=\frac{2(n-k)}{2n-k-1}\le1 .
\]
The equality at \(k=1\) causes no loss, since \(c_{n,n}>0\). For \(n=1\) there is no ratio to test. Summation by parts gives the exact sign transfer
\[
 R^n(-1)^n A_n
 =\sum_{k=1}^n c_{n,k}(-k b_k)
 =\sum_{k=1}^n(c_{n,k}-c_{n,k+1})S_k .
\]
In particular \(S_k\ge\delta>0\) for every \(k\) implies \(R^n(-1)^n A_n\ge\delta[x^n]u>0\) for every \(n\).

The [transcript](../computations/cycle104.log) lists \(n,b_n,S_n,A_n\) through \(60\), checks each \(S_n>.01799\) there, and checks each pulled coefficient up to 24 lies inside the corresponding interval read from [rawlog103.log](../computations/rawlog103.log). The all-order step requires a bound for the remaining prefixes. For example it suffices that \(\sum_{k>60} k|b_k|<S_{60}\). Finite tests alone give no such bound.

