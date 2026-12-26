# The Laplace branches at infinity

Research supplement to [Transition99.tex](../paper/Transition99.tex). The numerical certificates use [infinity100.py](../computations/infinity100.py) and [its transcript](../computations/infinity100.log). The proof below uses the construction of Theorem 84 and includes the identification of the analytic germs at infinity. There is no sign assumption on the profiles beyond scaled order two.

## Statement

For a profile pair \(f_0,f_1\), with index zero even, use the two transforms
\[
 \mathcal F_\pm(y)=\int_0^\infty e^{-ys}(f_0(s)\pm f_1(s))\,ds.
\]
A scalar unit contributes its own constant when present. In particular the choice of including or dropping the constant of \(J\) has no effect on derivative estimates. Let \(F_\pm\) denote the two-component vectors corresponding to \(a,t\).

The transforms converge absolutely for sufficiently large real part and have analytic branches continuing to
\[
 \mathcal D=\{\Re y\ge20\}\ \cup\
 \{|\Im y|\ge25,\quad \Re y\ge-3|\Im y|/20\}.
\]
Use the large solution of \(u=y+\rho\log u\) with principal logarithm and put
\[
  \xi_\pm=\pm u^{-1/2},\qquad W_y=\Re y+\tfrac45|\Im y|+20.
\]
Write \(f(\xi)\) for the degree-60 truncation of the two input polynomials of §355, equivalently the pair returned by the function solve(60) in [profiles99.py](../computations/profiles99.py) using the exact constants and exact operations. Then each component satisfies
\[
  |F_\pm(y)-f(\xi_\pm(y))|\le 3\cdot10^{-17}(36/W_y)^{20}.
\]
All assertions about analytic continuation to the closed boundary mean that the values extend continuously to that boundary, with local analyticity also available by strict slack. The proof on the interior suffices for the integral bounds below.

For either character and each vertical ray \(y=x\pm i v\), \(v\ge26\), \(x\ge0\), one has
\[
 \int_{26}^\infty |\mathcal T_\pm''(x\pm iv)|\,dv<.00785,\qquad
 \int_{26}^\infty |\mathcal A_\pm''(x\pm iv)|\,dv<.01038,\qquad
 \int_{26}^\infty |\mathcal J_\pm''(x\pm iv)|\,dv<.01833.
\]
Here \(\mathcal T,\mathcal A,\mathcal J\) refer to \(t,a,J\), respectively. The choice of ray is independent of the character. The bounds also hold for the half-sum and half-difference separately, by the triangle inequality.

## Exponential integrability

Use the positive-degree part of the convolution algebra of §352 with norm \(\|v\|_b=\sum_i\int_0^\infty e^{-bs}|v_i(s)|\,ds\). Sum this over components. The norm is submultiplicative on products and the shift \(\mathcal X\) has norm at most one. The positive-degree forcing in §353 after removing its linear term is an entire series in the profile components, starting in total degree two. Its scalar coefficient absolute majorant converges on every bounded ball by the integral formula for \(S\) and the exponential series. Consequently in a ball of radius \(d\le1\) its norm is at most \(C d^2\), and its Lipschitz constant at most \(C' d\), with constants independent of \(b\ge0\).

For \(s>2\) the matrices \(M((-1)^i e^{-s})^{-1}\) are uniformly bounded. Keep the known solution on \(0<s\le2\) and iterate on its complement by applying the negative of these inverses to the nonlinear forcing. On the affine ball with prescribed initial segment and total norm at most \(d\), first take \(d\) sufficiently small that the new tail has norm at most \(d/2\) and the map contracts. Then take \(b\) sufficiently large that the known initial segment has norm below \(d/2\). This is possible by the \(O(s^{-1/2})\) bound at zero. The resulting \(L^1_b\) solution agrees almost everywhere with the continuous profile of Theorem 84. Indeed on each interval \((a,2a]\) with \(a\ge2\) only one unknown slot can occur, and its kernel consists of the known values on \((0,a]\). The \(O_a(1+y^{-1/2})\) kernel bound of §362 contracts in ordinary \(L^1\) on sufficiently short strips by integration in the remaining length. Induction on the strips proves equality. The same norm algebra gives exponential integrability for \(J-J_0\).

## Local equations and the branch parameter

In the notation of §353 define two vector functions, subtracting their values at the origin,
\[
 \begin{aligned}
  \mathcal C(a,t)&=\big((2+\chi)a-(1+a)t,\quad (U-V)/\alpha^2\big)-\text{constant},\\
  \mathcal B(a,t)&=\big((2-\chi)a+(1+a)t,\quad -rU/\alpha^2\big)-\text{constant}.
 \end{aligned}
\]
The transform converts convolution to multiplication and \(\mathcal X\) to the other character shifted by one. Thus
\[
 \mathcal C(F_\pm(y))+\mathcal B(F_\mp(y+1))=0 .
\]
The constant derivative matrices \(C_0=\mathcal C'(0),B_0=\mathcal B'(0)\) obey \(C_0+x B_0=M(x)\) and are the half-sum and half-difference of \(M(1),M(-1)\).

For \(\Re y\ge20\) solve \(u=y+\rho\log u\) on \(\Re u\ge25\) by contraction. For \(|\Im y|\ge25\) solve it on \(|\Im u|\ge25\) of the same sign. In the first case \(20+1.88\log25>25\). In the second the principal argument has the required sign. Each relevant half-plane is convex and the derivative bound is \(2/25\). On overlap the intersection is invariant, so the branches agree. In particular
\[
 |u|\ge25,\quad |\Im u|\ge|\Im y|,\quad \Re u\ge\Re y,\quad
 36\le W_y\le 2.1 |u|,\quad W_{y+1}=W_y+1 .
\]
The upper bound uses \(\sqrt{1+.8^2}+20/25<2.1\). Both \(y,y+1\) lie in a common defining region, so \(|u(y+1)-u(y)|\le25/23\). Thus \(w=u(y+1)/u(y)\) lies within \(1/8\) of one. Along the connecting segment the principal logarithms give \(\log w=\log u(y+1)-\log u(y)\). The equation for \(w\) is \(w=1+\xi^2(1+\rho\log w)\). By §356 this identifies the small analytic branch for \(|\xi|\le1/4\), and
\[
 \xi_\mp(y+1)=X(\xi_\pm(y)),\qquad X(\xi)=-\xi\,w^{-1/2}.
\]

## A frame eliminating first-order growth

Set \(C(\xi)=\mathcal C'(f(\xi))\), \(B(\xi)=\mathcal B'(f(\xi))\). For \(\beta_1=1,\beta_2=r\), take the columns \(p_j\) of \(P_0\) in the kernels of \(M(-1/\beta_j)\) as follows,
\[
 P_0=\begin{pmatrix}
 A_* & 1\\
 1 & [2(1-1/r)+\chi(1+1/r)]/(1+1/r)
 \end{pmatrix}.
\]
The roots are distinct and \(C_0\) is invertible, so these are independent eigenvectors of \(C_0^{-1}B_0\). Define \(Q_0=C_0P_0\) and the matrix \(S\) by
\[
 S_{1j}=\frac{[Q_0^{-1}(-B'(0)-\beta_j C'(0))p_j]_1}{1+\beta_j},
 \qquad S_{2j}=0 .
\]
Primes on \(B,C\) here mean derivatives in \(\xi\). Let
\[
 P(\xi)=P_0(I+\xi S),\quad Q(\xi)=C(\xi)P(\xi),\quad
 V(\xi)=B(X(\xi))P(X(\xi)).
\]
The matrix \(Q^{-1}V\) has constant term \(D=\operatorname{diag}(1,r)\). Its first-order coefficient is
\[
 Q_0^{-1}(-B'(0)P_0-C'(0)P_0D)-DS-SD
\]
by \(X'(0)=-1\). Its **first row** vanishes exactly. This removes a potentially non-summable first-order gain in the weak direction. Numerical inclusions of zero at the first two orders merely test the implementation.

## Verification of matrix and defect bounds

All matrix norms below are the maximum absolute row sum. The verifier builds the degree-60 pair with the triangular equations of §§355–356 and recomputes the images through degree 420. Later choices of unknown coefficients do not affect the computed pair. Set \(q=\det Q\), \(H=\operatorname{adj}(Q)V\), and
\[
 R(\xi)=\mathcal C(f(\xi))+\mathcal B(f(X(\xi))) .
\]
The code uses AP, BP, H0 and H for \(Q,V,q,H\). Its R0 and R1 leave constants in place when forming analytic expressions and omit them in the defect estimate. They vanish in degrees 1 through 60 by triangular cancellation, irrespective of enclosure widths. For an analytic expression \(z\), write \(L_j(z)=\sum_{k\ge j}|z_k|(1/5)^{k-j}\). On the smaller disk \(|\xi|\le1/5\) the verifier certifies
\[
 \begin{aligned}
 |q(0)|-L_1(q)/5&>4,\quad
 L_0(Q_{ij})<5,\\
 L_2(H_{11}-q)+L_2(H_{12})&<19,\quad
 L_0(H_{21})+L_0(H_{22})<1,\\
 (1/5)^{61} L_{61}(R_i)&<4\cdot10^{-25}.
 \end{aligned}
\]
Here the constant and linear terms excluded in the first-row difference are zero by the frame construction. It follows that
\[
 \|Q^{-1}\|_\infty<5/2,\qquad
 \|Q^{-1}V\|_\infty\le1+5|\xi|^2,\qquad
 \|R(\xi)\|_\infty\le 4\cdot10^{-25}(5|\xi|)^{61}.
\]

For clarity, the finite sums in the code stop at degree 419 and use the following analytic remainders. At \(|\xi|\le1/4\) both the original and shifted arguments have modulus at most .27. On this larger input disk the polynomial coordinate sums are below .6 and \(\|P\|_\infty<3\) by direct bounds on the coefficients. The expressions \(\mathcal C,\mathcal B,J\) have modulus below \(10^5\) even after each coordinate is perturbed by at most \(1/4\), by the estimates in §356. This bound also holds for the combined residual with constants subtracted, as is immediate from \(|h|\le1.85\), \(|t|\le.85\), \(|\cosh(\alpha h)|,|S(\alpha h)|\le e^{1.85}\), \(e^{|\alpha t|}\le e^{.85}\), \(\alpha>.95\). By Cauchy each derivative entry has modulus at most \(4\cdot10^5\), so each entry of \(Q,V\) is bounded by \(2.4\cdot10^6\). The determinants, adjugate products and differences are all below \(10^{16}\). Thus the tails for \(L_j\) on the smaller disk are at most
\[
 5^j M\,(4/5)^{420}/(1-4/5)
\]
with \(M=10^5\) for the residual and \(10^{16}\) for the matrix tests. The implementation checks the available series order before these sums. All power series for derivatives come from the same analytic formulas audited in [Profile-review100.md](Profile-review100.md).

## A bounded analytic solution without a uniform contraction factor

Write the desired solution on each character as \(f(\xi)+P(\xi)e(y)\), omitting its sign subscript. Use the pointwise radius
\[
 E(W)=10^{-17}(36/W)^{20}.
\]
With \(e_+\) denoting the next error at \(y+1\) on the opposite character, iterate the map
\[
 e(y)\ \longmapsto\
 -Q^{-1}\{R+V e_+ + N_\mathcal C(P e)+N_\mathcal B(P(X)e_+)\}.
\]
Here \(N\) denotes the Taylor remainder after the linear term at the corresponding polynomial value. The factors \(Q^{-1},V,R,P\) are evaluated at the present \(\xi\), with \(P(X)\) evaluated at the shifted point. The combined nonlinear contribution after inversion has Lipschitz bound \(10^9 E(W)\) on this ball in the maximum input norm. Indeed a degree \(j\ge2\) term in either analytic expression costs at most \(10^5(24 E(W))^j\), using two coordinates, Cauchy radius \(1/4\), and the frame bound three. For the derivative sum use \(\sum_{j\ge2}j z^{j-2}\le3\) for \(0\le z\le24\cdot10^{-17}\), and \(2(5/2)10^5 \cdot 24^2\cdot3<10^9\). The map is interpreted on both characters together.

The linear Lipschitz factor in units of \(E(W)\) obeys
\[
 (1+5/|u|)\frac{E(W+1)}{E(W)}
 \le\frac{1+11/W}{1+20/W}\le1-5/W.
\]
The nonlinear factor is below \(1/W\), since \(WE(W)\le36\cdot10^{-17}\). Finally the defect divided by \(E(W)\) is less than \(1/W\). Indeed
\[
 W^{21}(25/|u|)^{61/2}\le(2.1\cdot25)^{21},\qquad
 (5/2)\,4\cdot10^{-25}\,(52.5)^{21}<10^{-17}36^{20}.
\]
Thus the map preserves the ball. Its difference factor is at most \(1-4/W\) times the larger of the two input differences measured in their respective radii at \(y,y+1\).

Iterating from zero gives a unique solution in this ball. More precisely, after \(n\) iterations the normalized difference from any further iterate is at most \(2\prod_{j=0}^{n-1}(1-4/(W+j))\). The estimate follows by induction since along any chain of current or delayed evaluations the weight at step \(j\) is at most \(W+j\). This tends to zero locally uniformly. Every iterate is analytic in the interior, so its limit is analytic, and continuity extends to the closed set. The same reasoning works on sufficiently small open thickenings wherever the strict bounds on \(u,W\) continue to hold. In particular the above half-planes and sectors have slack because \(|u|>25\) even on the boundaries used. This proves the componentwise bound \(3E(W)\) for the constructed solution.

## Identification with the transform

It suffices to identify the solution for large positive real \(y\). Use the exact profile construction of §358, which gives for each character on \(0<s\le2\) the finite sum of the first 60 basis terms plus \(O(s^{61/2-1})\) near zero. The omitted input degrees start at 61 and the correction in §357 is of much higher order. On \(s>2\) exponential integrability gives an exponentially small contribution to the transform for real \(y\to+\infty\).

For each retained \(p=j/2\), the Laplace integral of \(E_p\) over \(0<s\le2\) equals \(u^{-p}+O(y^{-p-31}(1+\log y)^{31})\). One justification that avoids any global exchange of analytic series is to Taylor expand \(s^{\rho s}/\Gamma(1+p+\rho s)\) to order 30 in \(\rho\) on \(0<s\le2\). The remainder after multiplying by \(p s^{p-1}\) is bounded by \(C_p s^{p+30}(1+|\log s|)^{31}\), using bounded derivatives of \(1/\Gamma\) on the relevant compact interval and boundedness of \(s^{\rho s}\) there. Integration gives the claimed order. Each retained power-log term can be extended to \(s=\infty\) at exponentially small cost. Their full transforms are precisely the first 31 terms of the formal expansion of \(u^{-p}\) by §354. For the analytic Taylor remainder on the transform side let \(\rho\) vary complexly with modulus at most \(y/(8\log y)\). The fixed point equation for \(u\) contracts \(|u-y|\le y/2\) into itself for large real \(y\) on that disk. Thus \(u^{-p}\) is bounded there by \((2/y)^p\), and Cauchy's estimate at the fixed physical \(\rho\) gives the same remainder bound.

Summing the finitely many terms and using the omitted degree-61 power shows \(F_\pm(y)-f(\xi_\pm(y))=O(y^{-61/2})\). Since \(P^{-1}\) remains bounded near zero, the transformed errors eventually lie in the stated radius for every sufficiently large real \(y\). The preceding uniqueness argument restricted to the real ray identifies both solutions. Analytic continuation gives the desired equality and branches on \(\mathcal D\).

## Vertical second-derivative tails

Let \(y=x\pm iv\) with \(x\ge0\), \(v\ge Y=26\). For the polynomial inputs and the analytic response \(J(f(\xi))\), let \(z_j\) denote the ordinary Taylor coefficients in \(\xi\). We have \(|u|\ge v\), \(|u'|\le R=(1-2/Y)^{-1}\), and \(|u''|\le 2R^3/|u|^2\) by implicit differentiation. Therefore for \(p=j/2>0\),
\[
 |(u^{-p})''|\le p|u|^{-p-2}\{(p+1)R^2+2R^3/Y\}.
\]
A bound for the single-ray integral of the absolute second derivative of each analytic approximation is
\[
 \sum_{j=1}^{419}|z_j|\frac{p}{p+1}\{(p+1)R^2+2R^3/Y\}Y^{-1-p}
 +\frac{10^5}{Y}\sum_{j\ge420} j(4/\sqrt Y)^j .
\]
Here the Cauchy coefficient estimate uses \(|\xi|\le1/4\), and \(R^2+2R^3/Y<2\). The last tail is below \(10^{-30}\).

The errors in each input are smaller than \(3\cdot10^{-17}\) on the full domain. For \(J\) the analytic perturbation bound gives \(10^5(24\cdot10^{-17})/(1-24\cdot10^{-17})<3\cdot10^{-11}\). Apply this last allowance to all three quantities. A disk of radius \(.03v\) about \(y\) is inside the domain, since \(.97 v\ge25.22\) and \(-.03 v>-.15(.97v)\). The integral of the error in the second derivative is at most \(2\cdot3\cdot10^{-11}/(.03^2Y)<3\cdot10^{-9}\). Combining these estimates by interval arithmetic yields the three bounds in the statement. For a two-sided Fourier inversion one must count both rays. In particular the absolute contribution of the two omitted rays after two integrations by parts to the inverse of \(t\) at \(s>0\) is at most \(.00785\,e^{xs}/(\pi s^2)\) when the full vertical line is regular and the differentiated inversion formula is used. The same bound with the corresponding constant holds for \(a\) and \(J\). No assertion about the absence of poles, cuts or other singularities on the intervening low-frequency contour is needed for the high-frequency estimates themselves.

## Reproduction

Run the following in the package directory with Python 3.12 and python-flint 0.9.0.

    python -B infinity100.py

The script uses the initial definitions of profiles99.py, including the constant computations of drift99.py. It checks the order of each series before estimating tails. Its tests supply the strict scalar inequalities in the proof, with exact cancellation of low orders supplied by the frame identities and §355. The program does not perform a low-frequency continuation or a sign decision.

For an independent in-memory algebra check I also rebuilt the two residual series directly from \(\exp(\alpha t)\), \(\cosh(\alpha(1+a))\), \(S(\alpha(1+a))\) and \(S'=(\cosh-S)/(\alpha(1+a))\), differentiating before substitution. Both residuals and all eight derivative entries overlapped the verifier's corresponding coefficients in degrees 0 through 419. I substituted the flow back into \(1/v+\rho\xi^2\log v=1+\xi^2\) through degree 418. Every difference contained zero. The determinant lower bound exceeded 4.339, the first-row coefficient bound was below 18.755, the second-row bound below .594, and the larger scaled defect below \(2.824\cdot10^{-25}\). These redundant computations check implementation details. The strict inequalities and analytic cancellation identities supply the proof.
