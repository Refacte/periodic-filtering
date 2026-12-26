# From weak center signs to explicit geometric and algebraic scales

Research note for the setting of §§292–320. All constants below may depend on the fixed positive rate strictly below onset. There is no uniformity claim as the rate approaches either endpoint.

**Claim.** Assume the positive-degree coefficients of \(t\) in §308 are nonnegative. There exist a real \(\tau\in(0,1)\) and a rational \(\beta>1\) such that at \(J=0\) the masses of §303 obey
\[
 c_n\asymp_\lambda \tau^n(n+1)^{-\beta}
 \qquad (n\ge0).
\]
In particular \(c_{n+j}/c_n\le C_\lambda \tau^j\) for \(n,j\ge0\). The three expansions in Theorem 71 with their original errors and exact \(h_d\) follow at every even prefix and every sufficiently large prefix of either parity. All these statements apply without further assumptions through rate \(1/10\) by the proof of Theorem 69. No convergence of consecutive ratios is assumed.

## Common finite radius and propagation of positive mass

Write \(h=1+a\), \(u=\lambda C\), \(S_0=S(\alpha)\), \(Z=S(\alpha h)-S_0\) and \(E=e^{\alpha t}\). Theorem 72 gives coefficientwise \(a\ge c_*t\) and \(a_{n+1}\ge c_*t_1a_n\) for \(n\ge1\), with \(c_*,t_1,a_1>0\). Here \(c_*\) is the positive scalar lower bound in §319. Thus the radius \(R\) of \(a\) is finite and positive, and \(t\) has radius at least \(R\). Positivity gives \(Z\ge\alpha S'(\alpha)a\). The chord \(B_*=(1-r)E(S_0+Z)/S_0\) and \(Y=1-X\) both have radius exactly \(R\), since \(Y_n=(B_*)_n/(1-rz^n)\) and these multipliers are bounded above and below by positive constants. By §293 and strict positivity of \(Y_n\) for \(n\ge1\), this implies \(R>w_*\).

In fact \(Y_{n+1}\ge cY_n\) for \(n\ge1\) with some \(c>0\). Every power \(a^j\), \(j\ge1\), obeys the same lower ratio \(c_*t_1\), because increasing the index of its first factor by one gives an injection of the contributing tuples. So do \(Z\) and \(EZ\). The remaining contribution is controlled by
\[
 E-1\le\alpha tE\le CZE
\]
coefficientwise by the exponential series and the lower bound on \(Z\). Thus \(E(S_0+Z)\) has positive-degree coefficients comparable with those of \(EZ\), giving the bound for \(Y\). This lower ratio will exclude every zero of the leading trigonometric polynomial on the orbit closure, including any loss of a complete residue class.

## Continuation at the circle

The hat and endpoint equations give
\[
 hu=G(w):=\lambda\{1-h(zw)(1-C(zw))\},\qquad
 f(h,u):=e^{-u}\big(\cosh(\alpha h)+(u-\lambda)S(\alpha h)\big)
 =rY(zw)/Q .
\]
Here \(Q\) is the fixed chord constant of §308. To verify the second equation, the difference of the switch equations gives \(B_*=\lambda Q e^{-u} S(\alpha h)\), and the average gives \(Y=B_*C+Qe^{-u}\cosh(\alpha h)\). Subtract \(B_*\) and divide by \(Q\). Both right sides are analytic in \(|w|<R/\mu\).

Along the positive real radius approaching \(R\), \(h\ge1\) is increasing. If it were unbounded, \(u=G/h\to0\) and \(f(h,u)\to+\infty\), impossible since its right side remains bounded. Hence \(h,u,t,Y\) all stay bounded there. Nonnegative coefficients of \(a,t\) imply absolute convergence and continuity on the entire closed disk by taking radial limits. The same holds for \(Y\).

At each boundary point \(w_0\), let \(h_0,u_0\) be these boundary values. Reduce to a single analytic equation with an isolated root in the dependent variable at \(w_0\).

* If \(h_0\ne0\), set \(u=G/h\). The function \(f(h,G(w_0)/h)\) is nonconstant because it is analytic on \(h\ne0\) and grows exponentially along large positive real \(h\).
* If \(h_0=0\) and \(u_0\ne0\), set \(h=G/u\). At \(w_0\) the resulting function \(e^{-u}(1+u-\lambda)\) is nonconstant.
* If both vanish, \(f_u(0,0)=\lambda\ne0\). Solve the second equation for \(u=u(h,w)\) first. The remaining equation \(h u(h,w)=G(w)\) cannot be an identity at \(w_0\), since this would force \(u(h,w_0)=0\) and \(\cosh(\alpha h)-\lambda S(\alpha h)\) constant in \(h\).

For completeness, the isolated root here yields a convergent expansion in a fractional power of \(w-w_0\). Take a small circle around the root containing no other zero or boundary zero at \(w_0\). For \(w\) close enough its interior roots counted with multiplicity are roots of a monic polynomial with analytic coefficients, by the argument principle for the power sums and Newton identities. Divide out repeated factors over the field of meromorphic germs by taking the square-free part. In a sufficiently small punctured disk its coefficients are holomorphic and its discriminant is nowhere zero. The zeros there are the same distinct zeros as those of the original polynomial, as is also seen by factoring the polynomial over the field into distinct monic irreducibles with their multiplicities and shrinking the punctured disk to avoid any poles.

The roots stay inside the small circle, and analytic continuation around the puncture permutes finitely many branches. Passing to a finite root of \(w-w_0\) kills that permutation, and boundedness gives a removable singularity on this covering disk. The chosen branch agrees with the original on the interior by continuity and analytic uniqueness, since the intersection of the two open disks is connected and admits a branch of the finite root. The eliminated variable and \(Y\) inherit convergent local expansions by composition without dividing by a vanishing quantity. Thus every boundary point has a neighborhood free of other singularities. Compactness gives only finitely many singularities on the circle.

## Why exceptional phases cannot destroy the scale

For the singularities of \(Y\) on \(|w|=R\), let \(\nu>0\) be the smallest nonintegral exponent among their convergent local expansions. It exists because \(R\) is the finite radius of \(Y\) and all boundary values are bounded. Take an integer \(m>\nu+1\). At each singularity \(w_j\) subtract the nonintegral terms up through exponent \(m\), using the corresponding branches of \((1-w/w_j)^v\) analytic inside the disk. Each subtracted term is analytic at every other boundary point. The remainder on the circle is \(C^m\), as follows locally from the convergent expansion with the remaining fractional exponents all greater than \(m\). Therefore \(m\) integrations by parts bound its coefficients after multiplication by \(R^n\) by \(O(n^{-m})\). For \(v>0\) nonintegral the binomial formula gives
\[
 [x^n](1-x)^v=\frac{\Gamma(n-v)}{\Gamma(-v)\Gamma(n+1)}
 \sim \frac{n^{-1-v}}{\Gamma(-v)}.
\]
Consequently
\[
 R^n n^{1+\nu}Y_n=F(n\theta)+o(1),\qquad
 F(x)=\sum_{j=1}^l A_j e^{2\pi i x_j}.
\]
The frequencies \(\theta_j=-\arg(w_j)/(2\pi)\) for terms of exponent \(\nu\) are distinct modulo one, and their amplitudes \(A_j\) are the corresponding nonzero local coefficients divided by \(\Gamma(-\nu)\).

The closure \(K\) of this orbit in the torus is a compact group with every forward and backward orbit dense in \(K\). Indeed positive multiples return arbitrarily close to zero by pigeonholing, with exact periodic returns included. Thus any signed multiple is a limit along arbitrarily late positive multiples, and likewise with the direction reversed. The closure agrees with the closure of the cyclic subgroup, and translation by any of its members preserves it.

Taking subsequences approaching each \(x\in K\), positivity and the lower ratio give \(F(x)\ge0\) real and \(F(x+\theta)\ge cR F(x)\). A zero would force zeros along the entire backward orbit, hence on \(K\). That would contradict invertibility of the ordinary Vandermonde on the distinct frequencies, evaluated at \(0,\theta,\ldots,(l-1)\theta\). Compactness gives \(\min_K F>0\). This excludes vanishing even when distinct frequencies have rational differences. In particular there is no exceptional phase on a connected component of \(K\). At \(J=0\), \(c_0=A\) and \(c_n=A w_*^nY_n\) for \(n\ge1\). Taking \(\tau=w_*/R\in(0,1)\) and \(\beta=1+\nu>1\) rational gives the claim about masses, absorbing the finitely many early positive coefficients in the constants.

Strict positivity of \(F\) does not imply convergence of consecutive mass ratios. For instance \(2+(-1)^n\) is bounded away from zero and its successive ratios oscillate. Nor is there a reason from this argument alone to require \(\nu=1/2\).

## Calibration for every even prefix and all sufficiently long prefixes

The absolute majorant in §297 now holds with \(u=\tau\) and an extra factor \(\mu^{B|\kappa|}\) for a partition \(\kappa\). The normalized determinant \(\Delta_d/W_d\) lies between 1 and a fixed positive constant for every even \(B\), since all subset weights are positive. For all sufficiently large \(B\) of either parity the sum of all nonempty normalized partition magnitudes is \(O(\mu^B)\), uniformly in \(d\). Thus the normalized determinant lies between \(1/2\) and \(3/2\) there. The finitely many odd prefixes outside these arguments are excluded. On the included prefixes,
\[
 |h_d|\asymp_\lambda c_d\mu^{Bd+2T_d},\qquad
 |h_d/h_{d-1}|=O_\lambda(\mu^{2d-2}).
\]
Here \(h_d=\Delta_{d+1}/\Delta_d\) is the norm ratio of §297, distinct from the width function \(h(w)\) above. These bounds follow from dividing consecutive normalized determinants and the exact first-subset ratio \(W_{d+1}/W_d=c_d z^{Bd}\mu^{2T_d}\prod_{j=1}^d(1-z^j)^2\).

The adjugate and reversal estimates in §§297–298 use only the absolute majorant and the uniform lower bound on the normalized determinant. They hold with the original errors since \(\sum_{\kappa}C_1^{\ell(\kappa)}\tau^{|\kappa|}\mu^{2\sum_i(i-1)\kappa_i}\mu^{-\ell(\kappa)}<\infty\). The reciprocal products at each fixed radius \(0<\sigma<1\) obey the same bounds. Thus §§315–318 give Theorem 71 with the original \(O_\lambda(\mu^{2d})\) errors and exact \(h_d\). In particular
\[
 \mathcal F_{B,d}\asymp_\lambda
 p_{B+2d}\tau^{2d}(d+1)^{-2\beta}\mu^{2Bd+4T_d}
\]
uniformly on those prefixes and all widths. This improves the weaker even-prefix bound in [the density review](Density-review98.md) under the additional center hypothesis.

For odd \(B\) in the remaining finite range, cancellation in the signed determinant needs separate control. Positivity of the trigonometric amplitude excludes a loss of a mass but does not, by itself, prove a lower bound on that signed sum. The argument does not determine the exact normalized limit in §296. It uses center signs at all orders, which the finite check through order 64 does not provide by itself.


## Independent check of a single square root through one quarter

Assume \(0<\alpha\le1/16\) and the coefficientwise cone bounds \(0\le t\le1.07a\), \(a^2\le3.4a\). These follow through rate \(1/10\) from §§309–312. For the rest of the interval this calculation uses only these two consequences of [the new cone argument](Cone-review98.md), whose interval certificate is separate. In this regime there is exactly one singularity of \(Y\) on its circle, the positive real point \(R\), and \(\nu=1/2\).

Put \(x=\chi-t=u/\alpha-2\), \(b=\alpha h\), \(L(b)=S'(b)/S(b)\). Taking the determinant in the two analytic equations above gives
\[
 h f_h-u f_u=\alpha^2e^{-u}J,\qquad
 J=(h^2+x^2-4)S(b)+2x h S'(b).
\]
Indeed \(f_h=\alpha e^{-u}(\sinh b+(u-\lambda)S'(b))\) and \(f_u=e^{-u}(-bS'(b)-(u-\lambda)S(b))\). The sign corresponds to taking \(f\) as the first equation and \(hu\) as the second. A nonzero determinant gives regular continuation of \(h,u\), hence of \(Y\).

Here \(J_0=(\chi^2-3)S_0+2\chi S'(\alpha)\) lies in \((-3.01,0)\). I claim \(J_n>.97a_n\) for all \(n\ge1\). The following bound deliberately leaves the stronger positive terms unused. If \(P\) has nonnegative Taylor coefficients and converges at \(M=3.4\), then
\[
 [P(a)]_n\le \frac{P(M)-P(0)}M a_n,\qquad
 [tP(a)]_n\le1.07P(M)a_n.
\]
These follow by iterating \(a^2\le Ma\). In positive degrees retain \(2a\) and charge all potentially negative terms
\[
 3(S(b)-S_0)+2\chi t S(b)+2t h S'(b).
\]
All other terms are nonnegative after writing \(h^2-4=-3+2a+a^2\). The series at \(\alpha(1+M)\le.275\) give \(S<1.013,\ S'<.093\), for instance by keeping the first three nonzero terms and bounding the succeeding ratios by \(1/100\). Thus
\[
 J_n/a_n\ \ge\ 2-3(.013)/3.4-2.14(1.013/16+4.4\cdot.093)>.97.
\]

The positive real point \(R\) is singular by the nonnegative coefficients and finite radius of \(Y\), using §293. Thus \(J(R)=0\). Its absolutely convergent series has strictly positive terms of degrees 1 and 2 and of every higher degree. On the circle a second zero would force equality in the triangle inequality and \(w/R=1\), which is impossible. This excludes every other boundary singularity.

For the radial fold, first \(h(R)<1+3.01/.97<4.11\). For real \(b\ge0\), \(0\le L(b)\le b\) and \(0\le L'(b)\le1\), by the integral of \(e^{bv}\) against uniform probability on \([-1,1]\) and the variance formula under the exponential weight. Completing the square in \(J(R)=0\) gives \(h^2(1-L^2)\le4\), hence \(h(R)<2.08\) from \(L\le4.11/16\). Consequently \(-1.16\le x(R)\le1/16\). At fixed \(hu=G\), \(dx/dh=-(2+x)/h\), giving
\[
 \partial_h(J/S)\big|_G
 =2h-\frac{2x(2+x)}h-4L+2xh\alpha L'
 \ \ge\ 2-\frac{2(2+1/16)}{16}-\frac{4(2.08)}{16}
          -\frac{2(1.16)(2.08)}{16}>0
\]
at \(R\). Here \(h\ge1\), and \(x(2+x)\le0\) when \(x\le0\) in the stated range. Thus, for \(P(h,w)=f(h,G(w)/h)-rY(zw)/Q\), we have \(P_h=\alpha^2 e^{-u}J/h\) and \(P_{hh}\ne0\) at the limiting solution.

To exclude tangencies in the parameter, solve \(P_h=0\) analytically for its stationary point \(h_*(w)\) near \(R\). Then
\[
 P(h,w)=P(h_*(w),w)+(h-h_*(w))^2 V(h,w)
\]
with \(V\) analytic and nonvanishing locally. The stationary value cannot vanish identically, or the branch would be analytic. If it vanishes to even order the square root is analytic locally and the change of variable \((h-h_*)\sqrt V\) is invertible, again impossible. At odd order \(m\) the solution has \(h-h_*\) of exact order \(m/2\), and so does \(J\) along that solution, since \(P_h\) is a nonvanishing factor times each of \(J\) and \(h-h_*\). But \(J(R)-J(w)\ge J_1(R-w)\) on \(0<w<R\). Thus \(m=1\).

Finally at fixed \(G\), the derivative of the chord \(B_*=(1-r)e^{\alpha t}S(\alpha h)/S_0\) in \(h\) is
\[
 B_* \alpha\big((2+x)/h+L\big)>0
\]
at \(R\). The remaining contribution \(rY(zw)\) to \(Y\) is analytic there. Therefore the height really inherits the square root. The transfer argument above now yields \(c_n\sim K\tau^n n^{-3/2}\) with \(K>0\), and \(c_{n+1}/c_n\to\tau\). The hypotheses of Theorems 65 and 71 hold from \(J=0\) for every prefix, including odd prefixes. The coefficient estimates in the broader conditional result alone did not remove those odd-prefix exceptions.

