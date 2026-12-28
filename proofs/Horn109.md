# Critical passage and the nonzero odd Fourier coefficient

This is the critical part of the physical divergence argument. It constructs a connection function without assuming convergence of any mesh expansion. The effective calculation is in [horn109.py](../computations/horn109.py). It uses the exact critical normalization of [profiles99.py](../computations/profiles99.py), [Infinity100.md](Infinity100.md) and the previous stationary enclosure [Constant103.md](Constant103.md). The actual limit from nonzero mesh is proved separately in [Passage109.md](Passage109.md).

## 1. Variables and the explicit bounds used here

Use the analytic pair of equations \(\mathcal C(Z_j)+\mathcal B(Z_{j+1})=0\) in the width excess and center coordinates of the local equations in Infinity100. In both blocks the second component includes division by \(\alpha^2\). The unshifted constants of their sum cancel by \(\tanh(2\alpha)=\alpha\). Write \(s=\pm1\), \(\rho_c=\sigma(0)\in(1.88,2)\), and take the critical degree-60 polynomial \(f\) of Sections 355–356. Its linear center is positive and the cubic center coefficient is zero. This is also the degree-60 prefix of the exact analytic gauge at \(h=0\) by Section 420 and [Identity-review105.md](Identity-review105.md). Put
\[
 u=Y+\rho_c\log u,\quad t_s(Y)=s u^{-1/2},
 \qquad e_f=(1,\chi-2\alpha)^t .
\]
On \(\Im Y\le-27\), also after adding \(|d|\le .01\), the large solution is selected by contraction on \(\Im u\le-26\), with principal log. Write \(r_j=\max(26,|Y+j|/2)\). Then
\[
 r_j\le |u(Y+j+d)|\le 4r_j,\qquad
   (r_j/r_{j+1})^{3/2},\ (r_{j+1}/r_j)^{3/2}<1.04 .
\]
Indeed \(2(\log|u|+\pi)+.01<|u|/2\) for \(|u|\ge26\). The coordinate step is \(t_{-s}(Y+1)=X(t_s(Y))\) by the small quotient argument of Infinity100, valid on this half-plane as well.

Write \(C(t)=\mathcal C'(f(t))\), \(B(t)=\mathcal B'(f(t))\), and
\[
 L(t)=C(t)[f'(t),e_f],\qquad R(t)=\mathcal C(f(t))+\mathcal B(f(X(t))).
\]
On \(|t|\le1/5\) the needed inequalities are
\[
 \|L^{-1}\|_\infty<3,\quad
 \|L^{-1} B(X(t))e_f\|_\infty<1/6,\qquad
 |R(t)|_\infty\le4\cdot10^{-25}(5|t|)^{61}.                 \tag{1}
\]
For the first two, the checker uses degrees 0 to 419 in the sum of absolute coefficients at radius \(1/5\), with the constant separated in the determinant. It gives entries below 7, determinant modulus above 6 and each entry of the adjugate times the fast column below 1. The tail uses the larger circle \(1/4\). There \(|X|<.27\), the absolute polynomial sums at .27 are below .6 and \(\|f'\|_\infty\le60(.6)/.27<134\) there. The input Jacobian entries are at most \(4\cdot10^5\) as in Infinity100. Entries of the products and determinants are below \(10^{21}\) on the larger circle. The script charges \(10^{21}(.8)^{420}/.2\) per tested series. It reruns the earlier residual certificate. Exact vanishing through degree 60 comes from the triangular construction, never from an interval merely containing zero.

## 2. Transport with a small prescribed residual

Allow equations with right side \(g_j\) and \(\sum r_j^{3/2}|g_j|_\infty\le10^{-18}\). Write the orbit as
\[
 Z_j=f(t_{s(-1)^j}(Y+j+d_j))+e_f b_j .
\]
Given \(d_{j+1},b_{j+1}\), use \(t=t_{s(-1)^j}(Y+j+d_{j+1})\) at the current site. Solve for a change \(\delta\) in \(t\) and a fast coefficient \(b_j\). Define
\[
 E_j=4\cdot10^{-25}(25/r_j)^{30}+|g_j|_\infty .
\]
The solution satisfies
\[
 \max(|\delta|,|b_j|)\le |b_{j+1}|/4+4E_j,\qquad
 |d_j-d_{j+1}|\le100 r_j^{3/2}|\delta|.                    \tag{2}
\]
Here and below use the local inverse. To verify the first estimate, multiply the equation by \(L^{-1}\) and subtract the linear terms. The other linear term costs at most \(|b_{j+1}|/6\), the constant at most \(3E_j\). On the polydisk of radius .01 in \(\delta,b_j,b_{j+1}\), the unmultiplied equations are bounded by \(10^5\) using the bounds in Infinity100. On radius \(10^{-13}\), the nonlinear part after inversion has Lipschitz constant below .01 in maximum norm, since
\[
 \frac{3\cdot10^5}{.01}
 \sum_{l\ge2} l\binom{l+2}2 (10^{-11})^{l-1}<.01 .
\]
Thus the ball of the stated radius is invariant by contraction whenever inputs and that radius are in the small polydisk. For the time change integrate the derivative of \(t^{-2}-\rho_c\log(t^{-2})\) on the short segment, using a local log. Its modulus is at most \(100r_j^{3/2}\) if \(r_j^{3/2}|\delta|\le10^{-6}\). The change stays on the chosen branch by continuation.

Here are the closing estimates. The unforced sum \(\sum r_j^{3/2}E_j\) is below \(10^{-20}\), using at most 106 central lattice points and the two decreasing integral tails of \(\max(26,|\Re(Y+j)|/2)^{-28.5}\). With forcing, this sum is below \(2\cdot10^{-18}\). Multiply the first inequality in (2) by \(r_j^{3/2}\) and sum. With zero terminal data the resulting sum of weighted maxima is below \(2\cdot10^{-17}\), since \(1.04/4<.27\). This bounds every partial induction, justifies all smallness requirements including the time segment, and gives \(|d_j|<2\cdot10^{-15}\). With terminal \(|d|\le.001\), \(r^{3/2}|b|\le10^{-18}\) the same estimates give total change below \(3\cdot10^{-15}\).

Start at a finite right endpoint with the chart and let it go to infinity. On common intervals the output time and weighted fast coordinate depend holomorphically on the two terminal coordinates in the fixed scaled polydisk just described. They are uniformly bounded there, so Cauchy on smaller disks gives a uniform Lipschitz estimate, including when the length grows. Tails starting with zero terminal data have increments bounded by a constant times the corresponding tail of \(\sum r_j^{3/2}E_j\), tending to zero. This proves convergence, uniqueness among solutions using these local inverses and tending to zero in the two scaled correction coordinates at the right end, and local holomorphy in \(Y\) for zero forcing. For arbitrary forcing the same argument gives holomorphy in a scalar multiplying that forcing. The convergence is uniform on compact sets by the same summable estimates. The left limit
\[
                       D_s(Y)=\lim_{j\to-\infty} d_j
\]
exists for the unforced orbit by (2). It is bounded by \(2\cdot10^{-15}\). When \(-\Im Y\to\infty\), the sum tends uniformly to zero by comparison with the integral at that height, uniformly in \(\Re Y\).

## 3. Period, phase and residual sensitivity

Uniqueness at the right end gives \(D_{-s}(Y+1)=D_s(Y)\), hence period two. On the lower half-plane the bounded periodic function descends to a punctured disk in \(z=e^{-i\pi Y}\), extends at zero and vanishes there. Consequently
\[
 D_+(Y)=\sum_{l\ge1}c_l e^{-i\pi l Y},\qquad
 D_-(Y)=\sum_{l\ge1}(-1)^l c_l e^{-i\pi l Y},
 \qquad |c_l|\le e^{27\pi l}.                              \tag{3}
\]
We used only the weaker bound one in the coefficient estimate. The sign in the exponent is fixed by decay in the lower half-plane.

At one fixed \(Y\) allow nonzero \(g\) and write \(D_s(Y;g)\) for the limiting displacement. For \(G=\sum r_j^{3/2}|g_j|_\infty\le 10^{-19}\), Cauchy in the scalar multiplying \(g\) on radius \(10^{-18}/G\), with the above bound \(2\cdot10^{-15}\), gives
\[
                 |D_s(Y;g)-D_s(Y)|\le10^5 G .              \tag{4}
\]
This bound avoids propagating a box with uncontrolled dependency through thousands of implicit solves.

## 4. A two-sided finite certificate

Set \(Y=-44i,\ N=4000\). For each sign the program constructs a proposed sequence on \([-N,N]\) of dyadic complex points. The calculation of proposals by Newton steps is outside the trusted part. It extends these points for \(j>N\) by the exact critical chart at \(Y+j\) and for \(j<-N\) by the same chart translated by a computed dyadic \(d_s^*\) of modulus below \(10^{-58}\). Thus the proposed left displacement is exactly \(d_s^*\).

The interval tests in [horn109.py](../computations/horn109.py) use 510-bit precision for residual evaluation, after higher-precision critical coefficient generation. A direct evaluation of both rows uses exponential and hyperbolic formulas separately from the Newton iteration. Each of the 8000 interior residuals per character has maximum norm below \(10^{-112}\). Both joins have norm below \(10^{-85}\). For the chart coordinates, the tested residual for \(u\) is below \(10^{-136}\) with imaginary part below \(-26\). A box of half-width \(2\cdot10^{-136}\) in each coordinate encloses the true fixed point by contraction. The tested distance of every internal proposal to the corresponding unforced chart is below \(10^{-16}\).

To justify local branch selection for this test, at a given current step the implicit equation in the original two state variables has a unique solution near the chart. Its Jacobian at the chart has inverse \([f',e_f]L^{-1}\) of norm below 21 by the derivative bound in the checker. In a ball of radius \(10^{-12}\), the variation of that Jacobian is below .001 by Cauchy at input radius \(1/4\) with bound \(10^5\). Thus the mean Jacobian is invertible on all joins in the ball. Both the constructed solution of (2) with this prescribed residual and the proposed points lie there, using \(|d|\le2\cdot10^{-15}\), \(|\partial_Y t|<1\) and \(\|f'\|<5\) on .21. On the right tail the proposed chart is the solution with that forcing by uniqueness from infinity. Induction down the finite segment and then the exact translated left tail proves that the proposed points realize the forcing used in (4).

For \(|j|\ge N\), \(r_j\ge |j|/2\). With \(R=N/2\) the checker charges on each outer tail
\[
 5\cdot10^{-25} R^{3/2}(25/R)^{30}(1+N/27.5).
\]
This follows from the integral of \(x^{-28.5}\) and covers the small left translation by the same coordinate bound as in (2). The joins and internal segment cost at most
\((N+1)^2(2\cdot10^{-85}+2N\cdot10^{-112})\).
In total \(G<2\cdot10^{-74}\). By (3) and (4),
\[
 \left|c_1-\tfrac12 e^{44\pi}(d_+^*-d_-^*)\right|
 \le 10^5G e^{44\pi}+
       \frac{e^{(81-88)\pi}}{1-e^{-2(44-27)\pi}}<10^{-8}.
\]
The second term comes from the odd harmonics starting at three. Taking only one character would not permit that bound. The computed midpoint expression is in
\((.1060943,.1060944)+i(.0260907,.0260908)\).
Thus the disk-coordinate coefficient has real and imaginary parts in the respective boxes of radius \(6.1\cdot10^{-8}\) about .10609435 and .02609075.

Finally the previous stationary enclosure gives \(|\omega-1.82134305|<10^{-8}\) with character \(+1\) at the fold. The last interval calculation gives
\[
 \boxed{\quad -.03928<\Im\left(-\tfrac12 c_1 e^{-i\pi\omega}\right)
                                      <-.03927 .\quad}       \tag{5}
\]
Equation (5) is a critical certificate. Its use in the physical problem requires the nonzero-mesh matching proof as well.

## 5. Shift and precision check

[shift109.py](../computations/shift109.py) repeats the same interval method on a displaced lattice. Take \(Y=1/4-46i,\ N=4800\), both characters at 560 bits and join tolerance \(10^{-87}\). This shares the exact coefficient generation and equations with the first checker. It changes the phases, window and enclosures. In the integral tail estimate use \(R=(N-2)/2\) and \(1+(N+2)/27.5\), since \(|Y+j|\ge |j|-1/4\). The central bound on the weights is \((N+3)^2\). The odd projection now uses the factor \(e^{46\pi+i\pi/4}/2\) multiplying the difference. Its midpoint is in
\[
 (.10609434544,.10609434545)+i(.02609072040,.02609072041)
\]
and the combined forcing and higher harmonics cost less than \(4.2\cdot10^{-9}\). It verifies the same sign enclosure and \(241<-e^{\pi^2}\Im C/\pi<242\) using the wider box of Part 4. The upper bound concerns this constant, with no claim of an upper bound 242 for the signed limsup.

