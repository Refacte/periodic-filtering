# Positivity on the whole inverse-gap scale

The proof combines [Bridge100](Bridge100.md), [Infinity100](Infinity100.md) and the verified compact continuation below. The latter is implemented by [contour100.py](../computations/contour100.py). All decimal endpoints in the estimates are rational bounds. Computations are outward with python-flint 0.9.0. Binary floating point is used for Newton proposals, exactly representable dyadic geometry and step selection. No unverified residual tolerance establishes existence.

For \(s>0\), both parity profiles of the switch center \(t\) and of the Jacobian \(J\) are strictly positive. Furthermore for \(f=t,J\) there is a constant \(b_f>0\) such that, on either parity,
\[
 f_i(s)\sim \frac{b_f}{4\sqrt\pi} e^{\omega s}s^{-3/2},\qquad
 233/128<\omega<233/128+.002 .
\]
Here \(b_f\) is the negative of the square-root coefficient of the plus character at the real fold \(\omega\). The two parities have the same leading coefficient for each observable. All assertions about transforms of \(J\) below use its total analytic expression. Subtract the constant at zero inputs before Fourier inversion. This real constant changes no jump or derivative.

## 1. Local equations and the finite domains

Use the characters \(F_\pm=(\mathcal A_\pm,\mathcal T_\pm)\) of Infinity100. At argument \(y\), write \(A,T\) for their two values, \(A',T'\) for the other character at \(y+1\). A prime on a function of a continuous variable instead denotes differentiation. Use the constants \(\alpha,\chi,r\) of §353. Define
\[
 e=e^{\alpha T}\cosh(\alpha(1+A)),\quad b=\alpha e^{\alpha T}S(\alpha(1+A)),\quad
 d=\partial_A b=(\alpha e-b)/(1+A).
\]
The entire extensions are used at removable divisions. Set
\[
 G=(2-\chi)A'+(1+A')T',\qquad U=r(e'+(2+\chi-T')b'),
\]
where \(e',b'\) are evaluated at the shifted pair. The equations in the verifier are
\[
 (2+\chi)A-(1+A)T+G=0,\qquad e+(\chi-2-T)b-U=0 .
\]
These are the Laplace equations after multiplying the second row by \(\alpha^2\). The constant in each row vanishes by \(r=e^{-4\alpha},\chi=\tanh\alpha\). The two Jacobians are given directly by differentiating, using \(\partial_A e=\alpha(1+A)b,\ \partial_T b=\alpha b\). In the second column of the delayed row there is a minus sign from moving \(U\) to the left.

The plus region is the upper rectangle \([1,24]\times[0,26]\) in real and imaginary coordinates, except initially the indentation
\[
 1.8125<\Re y<1.828125,\qquad 0\le\Im y<1/128.
\]
The minus region uses the same rectangle starting at \(1.5\) with no indentation. At height 26 and on the right both overlap the analytic regions in Infinity100. Conjugation supplies the lower rectangles. We fill the indentation by the fold argument below. In particular the continuation is checked on the intervening domain used to deform the inverse integral. Verification on isolated vertical lines would not suffice.

## 2. Disk certificates

All polynomials in this part are in a local parameter \(z\) on \(|z|\le1\), with argument \(y=y_0+h z\). A polynomial pair includes degrees 0 to 29 and has a scalar uniform error in each coordinate. The norm of a polynomial is the sum of absolute coefficients. The subscript 5 will mean the same sum weighted by \(5^j\). All computed polynomial residuals in this proof are formed anew with ball arithmetic. A tentative solution from Newton steps, even if rounded in forming the proposal, is subsequently treated as an arbitrary fixed polynomial.

**Seed.** All seed disks satisfy \(\Re y_0-5h\ge16\) and \(\Re y_0-h\ge20\). On the larger disk the equation \(u=y+\rho\log u\) contracts \(\Re u\ge20\) into itself, since \(16+1.88\log20>20\). This agrees on the unit disk with the solution in Infinity100. The constant approximation is tested for real part above 24 and residual below \(10^{-65}\), so coordinate radii \(10^{-63}\) suffice. For higher coefficients use
\[
 n(u_0-\rho)u_n=h u_{n-1}-\sum_{i=1}^{n-1}i u_i u_{n-i},
\]
from \((u-\rho)u'=hu\). Composition with the degree-60 pair is exact through degree 29 up to verified rounding below \(10^{-29}\) in norm. At radius five the argument of the degree-60 pair is at most \(1/\sqrt{20}<.25\). Its norm there is below one by the degree-60 coefficient bound in Infinity100. The omitted tail is below \(5^{-30}(5/4)\). The error \(2\cdot10^{-16}\) includes the \(3\cdot10^{-17}\) error of the analytic transform on the unit disk.

**Regular step.** Write \(R\) for the two residuals, \(D_0,D_1\) for their current and shifted Jacobians at polynomial inputs, and \(P=D_0(0)^{-1}\). The unit norm of each argument is below 1.35 and its radius-five norm below 2. On radius five every residual, entry of either Jacobian and the expression for \(J\) has modulus below \(10^5\). Indeed \(|1+A|\le3,\ |T|\le2\), and \(S,S',\cosh,\sinh\) at \(\alpha(1+A)\) cost at most \(e^3\) by the integral. Thus each omitted series costs at most
\[
 \tau=10^5\,5^{-30}(5/4).
\]
The Jacobian of \(R\) in all four variables is Lipschitz with constant 1000 in maximum norms on inputs of modulus at most 1.36. For example \(e^{1.36}<4\), \(|S^{(j)}|,|\cosh^{(j)}|\le\cosh(2.36)<5.4\) for the derivatives used here by averaging absolute exponentials. Each unshifted second derivative in the second row costs at most \(4(1+3.36+2)5.4\). The shifted contribution uses the bound \(4r(1+4.36+2)5.4\). Four terms of each kind suffice and cross derivatives between blocks vanish. The first row is immediate. For the separate \(J\), the first derivative row sum is below 200 there by §353 and the integral bounds.

For a shifted error \(e_0\) the code computes
\[
 R_*=\max_i(\|(PR)_i\|+e_0\sum_j\|(P D_1)_{ij}\|),\qquad
 K=\|I-P D_0\|,\qquad M=\|P\|_\infty .
\]
Include the indicated \(\tau\) bounds before combining rows. The second norm is the maximum row sum in polynomial norm with exact cancellation of the constant coefficient. The use of the same row for the two terms of \(R_*\) retains their dependence. With \(W\) rounded upward from \(1.04R_* /(1-K)+10^{-22}\), the tests give
\[
 K<.79,\quad W<10^{-8},\quad 1000M\max(W,e_0)^2<.035(1-K)W,
 \qquad K+5\cdot10^{-5} M<.95.
\]
The map subtracting \(P\) times the exact residual with the true shifted arguments therefore sends the uniform ball of radius \(W\) into itself. Indeed its displacement from the polynomial proposal is at most \(R_*+KW+.035(1-K)W<W\). At each point it is contractive even up to distance \(5\cdot10^{-8}\) from the proposal. This proves existence and analyticity in the disk and the local uniqueness needed below.

**Tiling and identification.** At \(\Re y\in[24,25]\) use the seeds. Translate left one unit, swapping characters, and solve on each tile. The disk of a square of side \(d\) has radius \(7d/8\), so every point in the square has parameter modulus at most \(4\sqrt2/7<.82\). A failed test triggers subdivision. The four child disks lie inside the parent since \(2\sqrt2/7+1/2<1\). Polynomial restriction uses ordinary shifts and scales, with no truncation beyond the original degree. In the last layer omit the specified indentation and the portion to the left of the minus boundary. Its two real limits and the indentation corners are all dyadic. The test covers 1,739 nonseed tiles.

Induct from the right. The translated shifted solutions are already identified near every point of a shared edge. For every shared subedge of positive length the code checks the two proposals at its midpoint, including the interface with the layer on the right. The proposed values differ by less than \(10^{-8}\) and each true error is below \(10^{-8}\). Both actual roots are within the larger uniqueness ball of one proposal. Thus they agree at the midpoint and as germs there by the regular implicit function theorem. The identity propagates along the edge, with endpoints included by regularity. This also identifies the solution across the first interface with the infinity construction. Adjacent tiles cover a neighborhood of every vertex, with incident tiles connected along edges in the retained domain. The associated germs therefore define a single solution on the retained rectangle. Near height 26 it agrees with the solution of Infinity100 by the identity theorem in the connected overlap \(25<\Im y<26\) joined to the right half-plane. This argument needs neither a globally accurate initial guess nor an a priori choice of sheet on the left.

The auxiliary disks for the fold and vertical lines start at the same seed region, independently of the tiling. At their centers every translated layer is checked against the corresponding tile proposal, with tolerance \(10^{-8}\). The same induction identifies the germs. Where such a disk is used along an integration segment inside the rectangle, equality propagates from the center along the segment, including an endpoint on its upper lip. For a regular real center on the cut, this gives the local upper continuation. Conjugating the full construction yields the lower continuation. They coincide along the real portion connected to the original right half-plane by interval continuation. This applies to the minus ray down to \(1.5\) and the plus ray down to \(117/64\).

## 3. The one real branch point

Let \(y_0=233/128\), \(R_0=3/256\). Over \(|y-y_0|\le R_0\) the delayed pair is regular. For that pair the auxiliary disk is centered at \(y_0+1\) with radius \(1/8\), evaluated only to normalized radius \(3/32\). The enclosures of \(G,U\) use coefficient sums, with uniform error \(10e_0+\tau\) for errors of the delayed pair and analytic truncation. The derivative of the remaining error in disk units costs at most twice this by Cauchy. The constant 10 follows directly from the derivatives in the shifted equations. For example the first row costs at most \(2+1.36+2.36\), and for the second use \(r<.023\), \(|2+\chi-T|\le4.36\), \(|S^{(j)}|\le5.4\) and \(e^{1.36}<4\).

Write \(T=.88+.05\zeta\), \(A=(T-G)/(2+\chi-T)\). Put
\[
 F(y,\zeta)=e+(\chi-2-T)b-U,\qquad D(y,\zeta)=J(A,T).
\]
Here \(J\) uses the total scalar expression in §353. The quotient for \(A\) is regular on \(|\zeta|\le5\), where \(|T|\le1.13\), \(|G|<1.2\), \(|G'|,|U|,|U'|<1\), \(|2+\chi-T|>1.6\) and \(|A|<1.46\). The analytic expressions \(F,F_y,D\) are bounded by \(10^5\) there by the same elementary estimates as above. In particular \(F_y=-F_A G'/(2+\chi-T)-U'\), with \(F_A\) denoting the partial derivative of the second residual before elimination. The estimated series for \(F(y_0,\zeta)\) uses the central delayed proposals. Their scalar errors for \(G,U\) are below \(10^{-10}\) since the Taylor truncation vanishes at the center and the delayed error is below \(10^{-11}\). In the radius-five disk this costs less than \(10^{-7}\) for \(F\) since the derivative bound with respect to \(G,U\) is below 1000. On the unit disk both the error and its \(\zeta\) derivative are below \(10^{-6}\), including Cauchy tails beyond degree 29. The bounds for \(F_y,D\) already use full delayed enclosures.

Here are outward consequences of the tests in collar, allowing these errors. Write \(q\) for the midpoint coefficient of \(\zeta^2\) in the proposal at \(y_0\), with \(\Re q>.006\) and \(|q|<.0062\). Uniformly in the parameter disk, on \(|\zeta|\le1\),
\[
 |F-q\zeta^2|<.0028,\qquad |F_\zeta-2q\zeta|<.0026,\qquad
 \Re F_y<-.099,\qquad \Re D_\zeta>.159 .
\]
The first two estimates integrate the \(F_y\) bound along the radius from \(y_0\). The derivative difference on \(|\zeta|=.04\) is below .00036. At \(y_0\), for \(|\zeta|\le .04\) the constant term lies between .000129 and .000134 and the **nonconstant** sum costs less than .000021.

By Rouché there are exactly two roots in the unit disk counted with multiplicity, and one stationary point there, necessarily simple and inside \(|\zeta|<.04\). Denote it by \(\zeta_c(y)\). The stationary value \(m(y)=F(y,\zeta_c(y))\) is holomorphic and real on the real line. Its derivative has real part below \(-.099\), so integration on segments proves injectivity on the parameter disk. It is positive at \(y_0\) and negative at \(y_0+.002\), which proves there is exactly one collision \(\omega\). It is an ordinary square root since \(m'\ne0\) and \(F_{\zeta\zeta}\ne0\). The stationary point is a minimum on the real segment, since the derivative test at \(\pm1\) gives opposite signs. At \(117/64\) the outer tile has \(.8399<T<.8791\). There is no real root in \(|\zeta|\le.04\) there by the bounds on the central value and \(F_y\). Thus the smaller real root is selected. On the upper lip to the left of \(\omega\) it has negative imaginary part. Indeed the local real branch has negative square-root coefficient, and the two roots remain nonreal conjugates along that interval. Since \(D\) is real on real inputs there and \(\Re D_\zeta>0\), integration on vertical segments gives \(\Im D<0\) as well. The coefficient of the square root in \(D\) is also negative.

The disk contains the closed indentation because \(\sqrt2/128<3/256\). On the slit disk the simple roots can be labeled analytically by continuation, since no roots leave the unit circle. Its overlap with the retained upper domain around the indentation is connected. Matching the smaller root near \(117/64\) identifies the branch on the overlap. This completes the analytic continuation required for inversion.

## 4. Vertical integrals and the jump

For each of the observables let \(F_\pm\) now denote its scalar transform and put \(B(x)=-\Im F_+(x+i0)\). The fold gives \(B>0\) between \(1.8125\) and \(\omega\). For the remaining segment \([1,1.8125]\) take each real edge of a plus tile, split into 16 subintervals, and bound the variation of the proposal from the subinterval midpoint by the sum of absolute derivative coefficients at normalized radius .82 times the normalized half-length. Subtract also the scalar uniform error, \(W\) for the center and \(200W+\tau\) for the determinant. The code tests a positive lower bound on every subinterval. The cut ends and \(1.5\) are edges of the dyadic subdivision. Using left endpoints in the exponential gives the following verified strict lower bounds for both \(m=3,4\), with \(l_3=1,\ l_4=1.5\).
\[
 m^2\int_{l_m}^{1.8125}e^{m(x-1.5)}B(x)\,dx
 >
 \begin{cases}.75& f=t,\\3.2& f=J.\end{cases}                    \tag{1}
\]
For \(3\le s\le4\), \(s^2 e^{s(x-1.5)}\) is nondecreasing at every \(x\ge1\), by \(2/s+x-1.5\ge0\). For \(s\ge4\) keep \(x\ge1.5\) only. Thus (1) holds with \(s\) and the entire cut for all \(s\ge3\).

Take \(c_+=1,\ c_-=1.5\). On each vertical segment to height 26 use 43 verified disks with centers at the midpoints of contiguous subintervals whose half-length is .8 times the disk radius \(h\). For polynomial \(P\) in disk units with uniform error \(E\), the bound
\[
 |F''|\le h^{-2}\left(\sum_{j\ge2}j(j-1)|P_j|(.8)^{j-2}+50 E\right)
\]
follows by Cauchy. Include the infinite rays from Infinity100. The resulting integrals \(A_\pm=\int_0^\infty|F_\pm''(c_\pm+iv)|\,dv\) obey

| Observable | \(A_+\) | \(A_-\) | \(B(1)\) |
|---|---:|---:|---:|
| \(t\) | < .208 | < .568 | > .21 |
| \(J\) | < .819 | < 1.919 | > .92 |

The auxiliary disk centered at 1 of radius .1 also verifies \(\Im F_+'(1+i0)>0\) in each case, using the first normalized coefficient and the Cauchy error at the center. The minus value and derivative at \(1.5\) are real.

## 5. Inversion with the signs of the boundary terms

The exponential integrability proof in Infinity100 gives an initial inversion line far to the right. The profiles are continuous for positive \(s\) and locally integrable at zero. For precision, Fourier invert \(s^2 f\) on that line using the absolutely integrable second derivative of its transform. Two integrations by parts then identify the ordinary truncated inverse limit of \(F\), since \(F,F'\to0\) at vertical infinity. Here and below the constant of \(J\) has been removed. The high-frequency expansion and Cauchy estimates give these limits uniformly on bounded horizontal spans. Consequently closing the finite rectangles at heights tending to infinity adds a vanishing contribution. Move the two lines separately. On the plus cut the upper lip contributes \(-\Im F_+\) after including its conjugate and the contour orientation. The circle around the fold vanishes by boundedness.

For \(I_\pm=\Re\int_0^\infty e^{ivs}F_\pm(c_\pm+iv)\,dv\), integration by parts twice gives
\[
 I_\pm=-\frac{\Im F_\pm(c_\pm+i0)}s
       +\frac{\Im F_\pm'(c_\pm+i0)}{s^2}
       +\frac1{s^2}\Re\int_0^\infty e^{ivs}F_\pm''(c_\pm+iv)\,dv .
\]
Both derivative factors are complex derivatives in the Laplace variable. In particular it is the imaginary part of \(F'\) in the second term. Hence \(I_+>0\) at \(s\ge3\) by \(3B(1)>A_+\), and \(|I_-|\le A_-/s^2\). The inverse for parity \(i\) is
\[
 2\pi f_i(s)=\int_1^\omega e^{xs}B(x)\,dx
               +e^s I_+ +(-1)^i e^{1.5s} I_- .
\]
Combining with (1) proves, for \(s\ge3\),
\[
 t_i(s)>.18\,e^{1.5s}/(2\pi s^2),\qquad
 J_i(s)>1.28\,e^{1.5s}/(2\pi s^2).
\]
Bridge100 completes the positive half-line.

At the cut endpoint \(B(x)=b_f\sqrt{\omega-x}+O((\omega-x)^{3/2})\) for \(b_f>0\). Integrate the leading term and bound the remainder by rescaling \(s(\omega-x)\). Since \(\Gamma(3/2)=\sqrt\pi/2\) and both vertical contributions are exponentially smaller, the equivalents at the start follow with relative error \(O(1/s)\). The parity difference has magnitude at most \(A_- e^{1.5s}/(\pi s^2)\).

## Scope

This gives signs at every *continuous scaled order*. The grid convergence proof transfers them uniformly on every fixed positive compact interval. It does not assert uniformity as the right endpoint of that interval goes to infinity. A first failure on a sequence of physical grids approaching onset would have to escape every fixed scaled interval. The absolute finite-grid estimates needed there are a separate problem. See [the discrete supplement](Discrete100.md) for the uniform Fourier argument resolving this last step.
