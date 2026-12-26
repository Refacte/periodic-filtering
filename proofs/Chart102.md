# A discrete analytic coordinate through onset

Mathematical supplement. This construction uses neither a high-frequency projection of the sampled density nor a large exponential weight. It uses the exact shift of the discrete generating series. See [jet102.py](../computations/jet102.py), [Infinity100.md](Infinity100.md), [Measure-review102.md](Measure-review102.md) Part I §2, and the [inversion](Inversion102.md).

## 1. Parameter and polynomial equations

Set \(\epsilon=1-\mu^2,\ h=-\log(1-\epsilon),\ z=-\mu,\ \alpha=\lambda/4,\ \chi=\tanh\alpha,\ r=e^{-4\alpha}\). Use \(0<h\le10^{-20},\ |\alpha-\alpha_c|\le2h\) on the physical branch. This covers \(0<\lambda_c-\lambda\le4.7\cdot10^{-20}\). Indeed the scalar Rouché estimate in Measure-review102 holds for \(|\epsilon|\le10^{-6}\) with slope between \(-1.3,-1.2\) and error \(10^6|\epsilon|^2\). For gap \(g\) use the intermediate value theorem on \([0,g/4.75]\), where \(h\le1.001\epsilon\) and the rate decrease at the upper end exceeds \(g\). This argument uses just the scalar estimate, independently of the smaller region used for grid transport in that review.

Use the two constant-subtracted vector functions \(\mathcal C,\mathcal B\) of Infinity100 at the current parameters. The constant in their sum before subtraction is zero by \(\tanh(2\alpha)=2\chi/(1+\chi^2)\). For a variable \(\sigma\) near the limiting logarithmic coefficient \(\rho\), put
\[
 q=\xi^2,\quad d_0=1+(q+h)D,\quad X=-\xi d_0^{-1/2},\qquad
 D=\frac{\exp[h(1+\sigma\log d_0)/(1+\sigma h)]-1}{h}. \tag{2}
\]
Use the analytic value at zero mesh. For \(|\xi|\le1/4,\ |h|\le.0005,\ |\sigma|\le2\) this contracts \(|D|\le1.3\) strictly. Indeed \(|d_0-1|\le.0819,\ |\log d_0|<.086\), the image has modulus below 1.18 and the derivative below .14. Thus \(|X|<.27\). At \(q=0\) we have \(d_0=e^h\) by substitution, hence \(X'(0)=-\mu\). At \(h=0\) this is the original shift.

Seek a polynomial pair \(f_h=(a_h,t_h)\) of degree at most 60 without constants, and \(\sigma=\rho_h\). Hold \([\xi^3]t_h=0\) and \([\xi^{59}]t_h=[\xi^{59}]t_0\) fixed. Require
\[
 R_h=\mathcal C(f_h(\xi))+\mathcal B(f_h(X(\xi)))
\]
to vanish in orders 1 to 60, omitting just order 1 in the second equation. That equation follows from the first, since \(M(-\mu)\) has zero determinant and its first row is nonzero. This last step holds only on the physical curve. Off that curve the omitted equation is never used. At the critical point take the exact pair and scalar of §§355–356. They solve the retained equations by the triangular identities there. The last held coefficient fixes a free highest-order choice, while order three removes the freedom of changing the exponential scale.

## 2. Quantitative implicit solution

Take the sum of absolute coefficients weighted by \(4^{-j}\), across both inputs or both output rows, plus ordinary absolute values for scalar variables. Write \(L\) for the derivative of the retained equations in the 119 unknowns at zero mesh, \(K\) for the two columns in \(\alpha,h\). The finite inclusion tests give
\[
 \|L^{-1}\|_1<863,\quad \|L^{-1}K\|_1<1.55.
\]
Here and below the certificate is interval arithmetic with python-flint 0.9.0. The code restricts the output rows after differentiating the analytic residual. A polynomial variation gives \(C\,\delta f+B(X)\delta f(X)\) in the matrix notation of Infinity100. For the coordinate variation add \(B(X)f'_0(X)\delta X\), where \(\delta X=-X\delta d_0/(2d_0)\). At \(h=0,\sigma=\rho\), writing \(b_0=1-\rho q/d_0\), implicit differentiation gives
\[
 (d_0)_\sigma=q\log(d_0)/b_0,\qquad
 (d_0)_h=D+q(D^2/2-\rho D+\rho D/d_0)/b_0 .
\]
The rate column at fixed substitution differentiates both exponentials, \(\chi,r\) and the factor \(1/\alpha^2\). The last derivative contributes zero in retained orders by exact cancellation. It is included in the high orders. The degree truncations in the two loops use that substitution of the right side for \(D\) at zero mesh gains a power of \(q\) per iteration.

On the joint complex ball of radius \(R=.0005\) about the base point including both parameters, the input norms at radius .27 are below \(.6+R(1.08)^{60}<.66\). Both residuals on radius .25 are below 500 in modulus. For example \(|\alpha|\in(.95,1),\ |\chi|<1,\ |r|<.03\), and \(|e^{\alpha t}\cosh(\alpha(1+a))|, |e^{\alpha t}\sinh(\alpha(1+a))/(1+a)|\le e^{2.32}\) by the integral formula. Include the subtraction at zero. For a displacement of sum norm \(b\le15h\), Cauchy on a complex line bounds the nonlinear remainder in the retained outputs by \(119\cdot1000 b^2/R^2\). The corresponding derivative bound is \(119\cdot5000 b/R^2\) by two directions of radius \(R/3\) about each point. The factors 119 use coefficient extraction on radius .25.

Subtracting \(L^{-1}\) times the retained equations contracts the ball of unknown increments of radius \(10h\) into itself, since the linear response costs at most \(4.65h\), the remaining displacement is below \(10^{17}h^2\), and the derivative norm below .01. The solution is real by conjugation and analytic at the origin by the implicit function theorem. Its difference from the linear response is at most \(10^{17}h^2\). In particular \(l_h=[\xi]t_h>0\).

The full defect satisfies
\[
 \|R_h(\xi)\|_\infty\le6.3\cdot10^{-23}(5|\xi|)^{61}
 \qquad(|\xi|\le.2). \tag{3}
\]
Indeed the base estimate is \(4\cdot10^{-25}\) in these units. Along each linear response direction the sum of the absolute terms in degrees 61 to 417 at .2 is below \(6\cdot10^{-23}\) by the certificate. Its tail is bounded by \(1500 R^{-1}(.8)^{418}/.2<10^{-32}\) by line Cauchy. Multiply by at most \(3h\). The remaining high orders cost at most
\[
 (500\cdot10^{17}/R+1000\cdot15^2/R^2)h^2(.8)^{61}/.2<6.2\cdot10^{-23}.
\]
The first term uses the nonlinear correction to the unknowns, the second the ordinary Taylor remainder. Only after projection onto the high orders are these estimates combined. For (3) use the exact cancellation of the first 60 orders and scale the high powers down from .2.

## 3. The frame is stable

Use the frame of Infinity100 with its **fixed** matrix \(S_0\) in \(P_h=P_{0,h}(I+\xi S_0)\). In \(P_{0,h}\) take the kernel columns
\[
 ((\chi+2(1-\mu)/(1+\mu))^{-1},1)^t,\qquad
 (1,\chi+2(r\mu-1)/(r\mu+1))^t.
\]
Indeed the quadratic determinant of \(M(x)\) has leading coefficient \(r\) times its nonzero constant coefficient by expansion in §353. Its known root is \(-\mu\). Thus the eigenvalues of \(C(0)^{-1}B(0)\) in this basis are \(1/\mu,r\mu\). Let \(Q_h=C_h P_h,\ V_h=B_h(X)P_h(X)\), evaluating derivatives at the corresponding new polynomial. On \(|\xi|\le .2\) we claim
\[
 \|P_h\|_\infty<3,\qquad \|Q_h^{-1}\|_\infty<3,\qquad
 \|Q_h^{-1}V_h\|_\infty\le1+.6h+5|\xi|^2 . \tag{4}
\]
The first estimate holds even on radius .27. To detail the perturbation, the base frame norm there is below 2.53 and \(\|S_0\|<.49\) by jet102. The change of \(P_{0,h}\) is at most \(50h\) by the displayed formulas, \(\chi>.7,\ |1-\mu|\le h,\ |\Delta r|\le2h\). In (2) the change in \(X\) on radius .2 is below \(20h\). For instance \(|d_0-1|\le.053\) there, and at fixed \(D\) the two partial derivatives of the right hand side of (2) in \(h,\sigma\) are bounded by 10 and 1, respectively, by the exponential series. Divide by \(1-.14\) and use \(|\Delta\sigma|\le10h\). Both shifted arguments lie within .21. On radius .21 the polynomial derivative is below 15 by Cauchy and its change at fixed argument is bounded by \(10h\). Thus the argument pairs at which derivatives are evaluated change by at most \(310h\).

For clarity, on inputs of modulus at most .7 the derivative matrices \(C,B\) have row norms below 200 and Lipschitz constant below 1000 in max input norm and below 1000 in the real scalar \(\alpha\) along the rate segment. To see these coarse bounds write the second rows before differentiation as
\(\alpha^{-2}(e+(\chi-2-t)b)\) and \(-r\alpha^{-2}(e+(\chi+2-t)b)\) with \(e,b\) as in contour100. The integral \(b=\alpha\int_0^1 e^{\alpha t}\cosh(\theta\alpha(1+a))\,d\theta\) bounds each input derivative through order two of either \(e,b\) by \(e^{2.4}<12\). A rate derivative after one input derivative costs at most \(12(2+2.4)\) per such factor. Use \(|\chi'|\le1,\ |r'|<.12,\ |(\alpha^{-2})'|<2.34\), and the multiplier of \(b\) has modulus below 2 for the current row and below 4 for the delayed row with prefactor \(r<.03\). The first rows are elementary. The resulting changes of \(Q,V\) are each below \(2\cdot10^6 h\), including the argument change in \(P_h(X)\). The inverse bound follows from the base bound \(5/2\), and the quotient changes by at most \(10^8 h\) by subtracting the two matrix equations.

At the origin this quotient changes by at most \(.51h\) by its exact eigenvalues (use \(|r'|<.12\)). The difference after subtraction of its constant is bounded by \(10^9 h|\xi|\) by Schwarz on radius .2, applied to scalar row tests. This is at most \(.05h+.1|\xi|^2\) by completing the square. The base estimate is \(1+(19/4)|\xi|^2\) by the determinant test of Infinity100, which gives (4). Thus no exact first-order cancellation at **positive** mesh has been assumed.

## 4. Uniform coordinates on the periodic band

Put \(y=x+i t,\ H=\pi/h,\ v=\operatorname{dist}(t,2H\mathbb Z),\ d=e^{-hx}\), and restrict to
\[
 x\ge20\qquad\text{or}\qquad v\ge25,\quad x\ge-.1v .
\]
Reduce the imaginary part before estimating or comparing with the limiting solution. Keep the full imaginary part in the half-exponential of (5), which carries the sign. Define
\[
 \phi(y)=(1-e^{-hy})/h,\quad p=\phi(y),\quad
 W=20+\phi(x)+.8\phi(v),\quad
 \sigma'=\rho_h/(1+h\rho_h).
\]
On this region choose the large solution
\[
 U=p+\frac{\exp(h\sigma'\log U)-1}{h},\qquad
 u=e^{hy}U,\qquad \xi_\pm=\pm e^{-hy/2}/\sqrt U . \tag{5}
\]
The logarithm and square root of \(U\) are principal. The critical formulas are \(U_0=u_0=y+\rho\log u_0\) for the unwrapped variable. The following bounds are useful
\[
 |u|\ge25,\quad 36\le W\le2.1|U|,\quad
 T=d/W\le .04,\quad W(y+1)=W(y)+d\phi(1). \tag{6}
\]

Here are details ensuring the branch and estimates are uniform all the way around the band.

* We have \(d<1.37,\ |p|\le3/h,\ \phi(v)\le|p|\). For the last inequality minimize \(|1-de^{-ihv}|\) over \(d\ge0\). On \([0,\pi/2]\), \(\sin b\ge1-e^{-b}\) follows since \(e^b\cos b\) first increases then decreases, and the endpoint difference is positive. Above \(\pi/2\) the minimum is one. Also \(|\phi(x)|\le|p|\). The lower bound for \(W\) is immediate for \(x\ge20\). Otherwise
\[
 W\ge20+(.8(1-e^{-b})+1-e^{.1b})/h,\qquad b=hv .
\]
By concavity and the endpoint at \(\pi\) the bracket exceeds \(.12 b\) for positive \(b\le\pi\) (one may use \(.11 b\) throughout). For \(v\le200\) it exceeds \(.69 b\). This proves the lower bound and \(W\ge .1v\).
* If \(|p|\ge1000\), the disk \(|U-p|\le3\log(2|p|)\) is disjoint from the nonpositive real ray. For negative \(x\) one has \(\Re p\ge-.118v,\ |p|\ge2v/\pi\) by the chord bound for \(d\ge1\). For nonnegative \(x\) use \(\Re p\ge0\). The correction in (5) costs at most \(1.9(|\log |U||+\pi)e^{2h(\log(6/h)+\pi)}<3\log(2|p|)\), and its derivative is below .003. Thus there is a unique analytic solution in the disk. Here \(|U|\ge.977|p|,\ |u|\ge700\), and \(W\le20+1.8|p|\le2.1|U|\).
* For \(|p|\le1000\), \(|x|,v\le1001\) by the real \(\phi\) bounds. Take the limiting branch of Infinity100. It has \(|U_0|\ge25.5\), since \(x\ge20\) gives real part above 26, and \(v\ge25\) gives imaginary modulus at least \(v+\rho|\arg U_0|\), which already excludes modulus \(\le25.5\). On the disk of radius \(10 h |y|^2\) about \(U_0\), the right hand side of (5) contracts with derivative below .09 and maps strictly inside by the exponential series. Indeed the displacement at the center is at most
\[
 h |y|^2+15h|\log U_0|+3h|\log U_0|^2< 4h|y|^2 .
\]
Here \(|U_0|\le2|y|\) by the equation and \(|U_0|\ge25.5\). The branch agrees at \(|p|=1000\) by inclusion in the first disk (use \(|U_0-y|\le1.89(\log(2|y|)+\pi)\)). Now \(|u|>25\) and \(W\le20+\sqrt{1+.8^2}|U_0|\) since \(\phi(x)\le x,\ \phi(v)\le v\). This proves (6).

For use in inversion, when \(20\le |y|\le 2\cdot10^{17}\) with unreduced \(|t|\le H\) in this domain,
\[
 |U-U_0|\le10 h|y|^2,\qquad |\xi_\pm-\xi^0_\pm|\le 50h\sqrt{|y|}. \tag{7}
\]
Indeed the same center displacement proof applies, since \(|U_0|\ge |y|/2\) by the equation. To identify with the large-\(p\) solution when \(|p|\ge1000\), the sum of the two logarithmic deviations and the difference \(|p-y|\) is below \(.06|y|\) directly from the two log bounds and \(h|y|\le2\cdot10^{-3}\). The whole joining segment stays off the negative axis by the angle estimate on \(p\) and has derivative bound .09 for the fixed point map. This proves the first inequality. For the second use the segment derivative of \(U^{-1/2}\) and \(|e^{-hy/2}-1|\le h|y|\). Hence the polynomial pairs differ by at most \(10h+750h\sqrt{|y|}\), using the radius .21 derivative bound. On the large disks in the last part of Inversion102, \(L\le v_{\rm center}\le H\), the folded height is at least \(.92v_{\rm center}\). If \(x\ge0\) use the minimum of the chord at fixed angle as above, obtaining \(|p|\ge v/\pi\) and \(d\le1\). If \(x<0\) use \(2v/\pi\) and \(d\le1.37\). In the first case the crude factor \(.977\cdot .92/\pi\) is slightly less than .3. For angles above \(\pi/2\) one has the sharper bound \(|1-de^{-ihv}|/d\ge\sqrt2\) when \(d\le1\), and below \(\pi/2\) use \(2v/\pi\). This proves \(|u|\ge.3v_{\rm center}\) in either case.

The shift identity is exact. Equation (5) gives
\[
 1+h u=e^{hy} U^{h\sigma'} .
\]
For \(w=u(y+1)/u(y)\), the ratio of \(1+h u\) at consecutive points is \(1+hD\), with \(w=1+(\xi^2+h)D\), since \(1+hu\ne0\). Along the segment,
\[
 |U'/U|\le \frac{1/|u|}{1-|\sigma'U^{h\sigma'}/U|}<.045
\]
by the same derivative bounds. Thus \(\log w=h+\log U(y+1)-\log U(y)\) is the small logarithm. Taking the ratio gives \(1+hD=\exp[h(1+\rho_h\log w)/(1+h\rho_h)]\). This puts \(|D|<1.3\) and identifies (2) uniquely. Consequently \(\xi_\mp(y+1)=X(\xi_\pm(y))\). Translation by \(2iH\) fixes \(U\) and exchanges the two coordinates, including across the ends of the reduced band.

## 5. Weighted solution and identification

Use \(f_h(\xi)+P_h(\xi)e(y)\) with the simultaneous iteration of Infinity100 on the two characters. In the correction variables the map is
\[
 -Q_h^{-1}\{ R_h+V_h e_{\rm next}
 +N_{\mathcal C}(P_h e)+N_{\mathcal B}(P_h(X)e_{\rm next})\},
\]
with Taylor remainders at the corresponding polynomial pairs. Take
\( E=10^{-17}d(36/W)^{18}\)
as pointwise radius. The linear Lipschitz factor measured in separate radii is at most
\[
 \frac{(1+10.5T+.6h)e^{-h}}{1+17.9T}
 \le 1-4T-.2h .
\]
Use \(18\phi(1)>17.9\), (6), \(e^{-h}\le1/(1+h)\), and \(T\le.04\). The nonlinear contribution costs less than \(2\cdot10^9 E<T\) by the Cauchy argument of Infinity100 with inverse bound 3 and the same \(10^5\) bound after radius \(1/4\) input perturbations. For the normalized free term after division by \(T\), (3) and (6) give
\[
 \frac{3\|R_h\|}{ET}
 \le 1.89\cdot10^{-5}\,52.5(52.5/36)^{18}
       d^{17}(25/|u|)^{11.5}<1 .
\]
The prefactor before the last two powers is below .89. For \(|p|\le1000\) use \(d\le1+1000h\), otherwise \(|u|\ge700,\ d\le1.37\). This is a self-map and, for each positive mesh, a uniform contraction in the weighted supremum norm. Its limit is analytic in the interior, conjugation symmetric and exchanged by the translation, and the input error is at most \(3E\). At zero mesh use Infinity100 directly.

Finally for \(x\to+\infty\), (5) gives \(U\to h^{-(1+h\rho_h)}\). The plus branch is single valued and bounded in the punctured disk with coordinate \(b=e^{-hy/2}\) by the full period \(4iH\). The singularity at zero is removable. Since \(E=O_h(|b|^2)\), its center has first coefficient
\[
 \tau_h=l_h h^{(1+h\rho_h)/2}>0.
\]
The minus branch is obtained by \(b\mapsto-b\). The transformed equations are therefore precisely the original discrete equations with argument change \(b\mapsto-\mu b\). Triangular uniqueness after the first coefficient identifies the branches with the original series of first center coefficient one evaluated at \(\pm\tau_h b\). All normalizing factors are positive. This proves the analytic input to Inversion102, with no inference from small residuals alone.
