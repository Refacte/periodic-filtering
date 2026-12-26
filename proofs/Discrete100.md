# All discrete orders near onset

Proof supplement. Use the estimates of [Grid-review100](Grid-review100.md), [Infinity100](Infinity100.md), [Bridge100](Bridge100.md) and [Contour100](Contour100.md). This proof treats the moving discrete orders left outside the compact convergence theorem. In particular it uses the **normalized error on a small initial block** in Part III of the grid proof. Local uniform convergence on open annuli alone would be insufficient.

## The result

Use the argument scale \(t_1=1\) and the positive coefficient scaling of §352. There exists \(\epsilon_0>0\) such that the following assertions hold for all subcritical rates with \(0<\epsilon<\epsilon_0\) sufficiently near onset. The four lists of positive-degree coefficients of \(t,a,J,-X\) are strictly positive in every degree. In particular Theorem 79 applies throughout a left neighborhood of onset.

More precisely, for \(f=t,J\) there are real parameters \(\omega_\epsilon\to\omega\), \(b_{f,\epsilon}\to b_f>0\), with common \(\omega_\epsilon\) for the two observables. Uniformly for \(s=n\epsilon/2\to\infty\) on both parities,
\[
 \widehat f_n=\frac{b_{f,\epsilon}}{4\sqrt\pi}
                  e^{\omega_\epsilon s}s^{-3/2}(1+O(1/s)).
 \tag{D1}
\]
The constants in this statement are uniform once the onset neighborhood is made small enough. Neither its width nor a uniform starting order in scaled coordinates is given numerically.

## 1. Exponentially weighted discrete estimates

Set \(h=\epsilon/2,\ s_n=nh,\ d_\epsilon=-\log(1-\epsilon)/\epsilon\). For the vector of width and center put \(u_n=\epsilon(\widehat a_n,\widehat t_n)\), \(n\ge1\), and \(u_0=0\). Ordinary Cauchy products now have no extra mesh factor. The argument delay is multiplication by \(x_n=(-1)^n e^{-d_\epsilon s_n}\). Use precisely the two residuals of §353 at the actual rate, ignoring scalar constants. The linear coefficient is \(M_\epsilon(x_n)\). Write \(\mathcal N_\epsilon\) for the terms of order two and higher. They are sums of entire functions of the current pair and entire functions of its delayed pair. Uniform on a compact rate neighborhood, their absolute degree coefficients have a summable majorant after any fixed exponential factor and any fixed polynomial in the degree, by the integral for \(S\).

Choose \(\eta>0\) small enough to use the quantitative grid theorem through \(2\eta\). For \(s_n\le2\eta\), \(|u_n|\le C\epsilon s_n^{-1/2}\) by §359. For \(s_n\ge\eta\), \(M_\epsilon(x_n)^{-1}\) is bounded uniformly. Indeed \(x_n\in[-e^{-\eta},e^{-\eta}]\), and the limiting determinant has no zero there. In the norm \(\sum_{n\ge1}e^{-b s_n}|u_n|\), the initial segment through \(\eta\) is bounded by \(C'/\sqrt b\), comparing with the integral of a decreasing function. Fix any sufficiently small target norm \(r_0\), then choose a fixed \(b\) sufficiently large. On the remaining segment iterate
\[
 u_n=-M_\epsilon(x_n)^{-1}(\mathcal N_\epsilon(u))_n.
\]
As in Infinity100, on the ball of norm \(r_0\) the new tail has norm \(O(r_0^2)\) and Lipschitz bound \(O(r_0)\), uniformly. The fixed point coincides with the original coefficients by triangular uniqueness. This argument establishes the domain of holomorphy used below without assuming any sign there.

In addition
\[
 \sup_{n\ge1}s_n e^{-b s_n}|u_n|\le C\epsilon .
 \tag{D2}
\]
It holds on the initial segment. On the tail, multiply the convolution formula by \(s_n\) and distribute this factor over the input slots. One slot takes the supremum and the others take their small weighted sum norms. The resulting bound is \(O(r_0)\) times the supremum through the preceding degree. Finite induction proves (D2). Increasing \(b\) by at least one also bounds all fixed higher moments of the weighted sum independently of \(\epsilon\).

## 2. Uniform estimates on the expanding Fourier interval

Write
\[
 F^\epsilon_\pm(y)=\sum_{n\ge1}(\pm1)^n u_n e^{-ys_n},\qquad
 H=\pi/\epsilon .
\]
The full imaginary period is \(4H\), and translation by \(2iH\) interchanges the two characters. The delay replaces \(F^\epsilon_\pm(y)\) by \(F^\epsilon_\mp(y+d_\epsilon)\). Use unnormalized Lebesgue measure in every frequency norm below. On any bounded real strip sufficiently far right we have, uniformly,
\[
 \|F^\epsilon_\pm\|_\infty\le r_0,\qquad
 \|(F^\epsilon_\pm)'\|_{L^2(-2H,2H)}+
 \|(F^\epsilon_\pm)''\|_{L^1(-2H,2H)}\le C.
 \tag{D3}
\]
For the first derivative apply Parseval. Its squared norm is bounded by \(4H\) times the product of the weighted first-moment supremum and first-moment sum, which is bounded by (D2).

We give the details of the second derivative because a pointwise bound times the period would lose the required uniformity.

**A Fourier estimate.** For a function \(g\in W^{2,1}(\mathbb R)\), the sum \(h\sum_{n\in\mathbb Z}g(nh)e^{-ivnh}\) has bounded unnormalized \(L^1\) norm on one period for \(0<h\le1\). The uniform bound on its modulus is \(\|g\|_1+h\|g'\|_1\) by integration over mesh cells. The sum of absolute second differences is at most \(h\|g''\|_1\) by the tent kernel. Multiplying by \(|1-e^{-ivh}|^2\) therefore bounds the product by \(h^2\|g''\|_1\), which gives the required integrable bound \(C/(1+v^2)\) on the centered period. Parity restrictions and signs just use averages of two translates. This also proves a uniformly bounded \(L^1\) Fourier multiplier norm for multiplication of the discrete coefficients by \(g(nh)\). Indeed the periodic convolution kernel is the displayed sum divided by \(2\pi\) when integrated against ordinary Lebesgue measure.

**The initial portion.** Choose a smooth real cutoff \(\psi=1\) up to \(\eta\), zero past \(2\eta\), on the positive half-line. For the second derivative on the line \(\Re y=x\), compare \(s_n^2\psi(s_n)e^{-xs_n}\widehat f_n\), \(f=a,t\), with samples of \(g_i(s)=s^2\psi(s)e^{-xs}f_i(s)\) on the matching parity. Extended by zero to negative arguments, these functions belong to \(W^{2,1}\) uniformly on each fixed bounded interval of such \(x\). Indeed the normalized continuum profiles are analytic at zero after removing \(s^{q_i-1+\rho s}\). The worst remaining leading power is \(s^{3/2}\), with locally integrable second derivative including the logarithmic corrections.

By (3) and the bounded bias in Grid-review100 the normalized errors are \(O(\epsilon\log(e/\epsilon))\). The ratio of the odd mesh weight to its continuum counterpart is uniformly bounded and differs from one by \(O(\epsilon/s_n)\), including \(n=1\) by increasing the constant. Even weights agree. Hence after the factor \(s_n^2\) the sample differences are uniformly \(O(\epsilon\log(e/\epsilon))\). Since there are \(O(1/\epsilon)\) samples and the Fourier coefficients carry \(\epsilon\), their error has \(L^2\) norm \(O(\epsilon\log(e/\epsilon))\) by Parseval. Its \(L^1\) norm is \(O(\sqrt{\epsilon}\log(e/\epsilon))\) by Cauchy–Schwarz. This proves the required bound on the initial portion.

**The complementary portion.** Write the nonlinear forcing in the form \(N_0(u)+\mathcal X N_1(u)\) where each \(N_j\) is entire with vanishing constant and linear terms. In coefficient units the second derivative of the tail is the sum of the second derivatives of the two unshifted nonlinearities multiplied, respectively, by
\[
 -(1-\psi(s_n))M_\epsilon(x_n)^{-1}x_n^j,\quad j=0,1.
\]
These are uniformly bounded Fourier multipliers by the preceding estimate. For each parity extend the functions evenly through zero, with value zero near zero. For \(j=0\) subtract the constant \(-M_\epsilon(0)^{-1}\) on the whole line and restore it as an identity multiplier times a matrix. The remainder and its first two derivatives decay exponentially at both ends, uniformly by the matrix formula. For \(j=1\) no constant is needed. The multiplier norm is independent of the chosen right line and \(r_0\).

By the ordinary chain rule, the second derivative of each \(N_j(F^\epsilon_\pm)\) has \(L^1\) norm bounded by
\[
 C r_0\|(F^\epsilon_\pm)''\|_1 + C\|(F^\epsilon_\pm)'\|_2^2 .
\]
The first term is absorbed by taking \(r_0\) small initially. Every norm is finite for each fixed mesh, by the slack between the exponential weight in (D2) and the chosen lines. This proves (D3).

## 3. Continuing on both frequency ranges

On compact subsets far to the right, \(F^\epsilon_\pm\) converge to \(F_\pm\) by the grid limit and the Riemann sums of mesh \(\epsilon\) in each parity. Small arguments contribute \(O(\sqrt\eta)\) on a window of length \(\eta\), and the distant tails are uniformly small by exponential slack. Locally uniform holomorphic convergence gives convergence of derivatives on smaller sets. We also have on bounded real strips far to the right
\[
 \lim_{V\to\infty}\ \limsup_{\epsilon\downarrow0}\
 \sup_{V\le|v|\le H}|F^\epsilon_\pm(x+iv)|=0.                    \tag{D4}
\]
After discarding both ends with uniformly small absolute sum, approximate the finite continuous profiles on a compact interval by step functions, uniformly in \(x\) on the strip. Uniform grid convergence gives the same absolute sum accuracy. Each step contributes at most \(C\epsilon/|1-e^{-iv\epsilon}|\le C'/|v|\) on this band. This argument uses the half-character band. On the whole period there is an additional copy at the translated origin.

For large \(|v|\) inside the band, continue left to the fixed line \(c=1.5\) in finitely many strips of width \(1/2\). The equations are precisely the current plus delayed equations of Contour100 with actual parameters and shift \(d_\epsilon\to1\). The current derivative at zero is uniformly invertible. Thus the implicit equation expresses the small current pair analytically in the small delayed pair with uniformly bounded first two derivatives and a fixed point at zero. All the shifted inputs are known in the preceding region since \(1\le d_\epsilon<2\) for small \(\epsilon\). The initial real range needed is a fixed bounded interval starting far enough to the right. The estimate (D4) is uniform in this real coordinate. Extend the band at both endpoints by one unit of height before propagation. Translation by \(2iH\) on the initial strip exchanges characters and brings the added portions back inside the band, still at high frequency. The overlapping continuations then agree on open neighborhoods of the endpoints. Choose the initial smallness sufficient for the finite number of steps by (D4). Uniqueness glues the solutions at overlaps. The first-derivative \(L^2\) and second-derivative \(L^1\) bounds propagate down these strips since the new derivatives are bounded by \(C|F'_{\rm delayed}|\) and \(C(|F''_{\rm delayed}|+|F'_{\rm delayed}|^2)\). The same estimates apply to \(J\) by composition. This proves uniform bounds on both upper and lower high-frequency bands.

For bounded \(|v|\), including a fixed overlap with those bands, continue by the same horizontal strips on compact regular charts. We give details because a purely local convergence result in \(s\) cannot by itself justify moving an inversion contour. First stop at \(\Re y=2\). The current derivative is invertible throughout the limiting compact region by Infinity100 (the frame bound and small correction) and the regular disk bounds of Contour100. In a small neighborhood of each point, the analytic implicit function theorem selects the root close to the limiting value. The delayed arguments stay inside the already constructed analytic region and the data converge uniformly there. Use a finite cover, with smaller overlapping neighborhoods and a uniform uniqueness radius for roots close to the limiting one. This gives the continued solution and local uniform convergence at the next step. The overlaps match by uniqueness. For the bounded imaginary intervals use a slightly larger compact set at each prior step, with enough room for derivative convergence. In the high-frequency overlap, the small solutions agree by the same uniqueness, choosing the junction height large enough for the limiting branch to be small as well.

In the last strip \(1.5\le\Re y\le2\), every delayed input has real part at least 2.5. They are therefore holomorphic across the whole strip and converge with derivatives. Treat the two lips of the plus branch as separate regular neighborhoods away from the fold. The minus branch is regular throughout. To include the fold, on a fixed small disk around \(\omega\) use the same scalar elimination as in Contour100. The equations \(F=F_\zeta=0\) there have nonsingular Jacobian since \(F_yF_{\zeta\zeta}\ne0\). Small uniform analytic perturbations preserve the real collision \(\omega_\epsilon\), which converges to \(\omega\). More explicitly the stationary point and stationary value are analytic functions of the complex argument on a smaller fixed disk, converge uniformly and have a simple stationary-value zero there. Factor the residual about the stationary point, absorbing the nonvanishing quadratic factor into an analytic change of variable. This gives the two branches analytic in \(\sqrt{y-\omega_\epsilon}\) in a common disk with uniformly bounded coefficients. Match the smaller real root on the right, then continue separately on the two lips. The radii, derivative bounds and positive signs of the negative square-root coefficients persist by shrinking once. Thus for \(f=t,J\) the upper jump factor on a fixed terminal interval satisfies
\[
 B_{f,\epsilon}(x)=-\Im F^\epsilon_{+,f}(x+i0)
  =b_{f,\epsilon}\sqrt{\omega_\epsilon-x}
   +O((\omega_\epsilon-x)^{3/2}),\qquad
 b_{f,\epsilon}\longrightarrow b_f>0.                           \tag{D5}
\]
Elsewhere down to \(c\) it stays uniformly bounded. Here scalar observables are evaluated on the character solutions, again removing the constant for \(J\). On the two lifted copies of the line \(\Re y=c\), values and first derivatives at height zero are bounded and second derivatives have uniformly bounded \(L^1\) norm through height \(H\), by the regular compact charts and the high-frequency argument.

## 4. Physical coefficients and the two ends of the contour

For \(s=s_n\) put \(Q(y)=F^\epsilon_{+,f}(y)+(-1)^n F^\epsilon_{-,f}(y)\). The period relation gives \(Q(y+2iH)=(-1)^n Q(y)\). At the upper and lower endpoints it holds throughout the horizontal deformation by analytic uniqueness from the right, also for derivatives. Since \(e^{2iHs}=(-1)^n\), the top and bottom horizontal contributions cancel exactly. On the initial line the coefficient formula is the full-period Fourier extraction, split into two halves. In particular \(\widehat f_n\) is \(1/(4\pi)\) times the integral of \(e^{ys}Q(y)\) in imaginary height over \([-H,H]\). This follows from \(4H\epsilon=4\pi\) and the fact that the two halves of the original transform have been folded together.

Move to \(c\), including the slit and both lips as in Contour100. We obtain
\[
 2\pi\widehat f_n=\int_c^{\omega_\epsilon} e^{xs}B_{f,\epsilon}(x)\,dx
       +e^{cs}\Re\int_0^H e^{ivs}Q(c+iv)\,dv.
\]
Two integrations by parts cost \(O(s^{-1}+s^{-2})\) inside the last term uniformly. Indeed in the full integral the boundaries at \(\pm H\) cancel by the identity just proved. The two values and first derivatives on the lips at zero are bounded, and the second derivative integral is uniformly bounded. Integrate (D5) on a fixed terminal interval by substitution \(v=s(\omega_\epsilon-x)\). The rest of the cut and the vertical term are exponentially smaller, uniformly. This proves (D1).

Choose a sufficiently large **fixed** \(S\) for positivity from (D1) on \(s\ge S\). On each fixed compact subinterval of \((0,S]\) positivity transfers by Theorem 84 and the strict continuum signs. For points tending to zero use §362. Equivalently, any hypothetical sequence of failures approaching onset must eventually escape every bounded scaled interval, contrary to (D1). The hat equation and the chord recover the other two signs. This proves the claimed neighborhood without giving a finite numerical value of \(\epsilon_0\).

## A radius consequence

Let \(R_\epsilon\) denote the radius in the argument scale \(t_1=1\) of §352. Taking \(n\)th roots in (D1) at each sufficiently small fixed mesh gives the exact relation
\[
 R_\epsilon=
 \sqrt{\frac{\epsilon}{2W}}\,
 \exp\left[-\frac{\epsilon}2
   \{\rho\log(1/\epsilon)+b+\omega_\epsilon\}\right].
\]
Thus \(R_\epsilon/\sqrt{\epsilon/(2W)}=1-\frac{\epsilon}2(\rho\log(1/\epsilon)+b+\omega)+o(\epsilon)\). The radius in a different argument normalization has to be rescaled. This does not determine the finite coefficient signs at intermediate rates.
