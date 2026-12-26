# The discrete contour, the moving collision and the uniform error

Review of Theorem 87, with quantitative perturbation estimates and a second proof of the required vertical bound. Line references count blank lines in [Discrete100.tex](../paper/Discrete100.tex) (T) and [Discrete100.md](Discrete100.md) (D). All estimates use the positive-degree part of each series. The constant of \(J\) is subtracted before inversion. The symbol \(b\) in the exponential tilt in §352 is fixed. I write \(\beta\) for the freely chosen real weight on the right.

**Verdict.** The qualitative conclusion survives under the preceding profile and continuation results. The compact perturbation must be made on separate upper and lower neighborhoods of the cut, with a real anchoring point to choose the correct root. Uniform boundedness of the moving series in §378 should be read on a smaller fixed disk, with the usual geometric bounds on the Taylor coefficients. General uniform bounds independent of Taylor order would require additional evidence and are unnecessary. Part II supplies explicit collar tolerances. Part III proves the inversion bound without the multiplier argument or the rate in Theorem 85. Neither these tolerances nor the qualitative proof alone provide a numerical endpoint for the rate.

## I. Line review of the discrete argument

### Parameters, recurrence and weighted bounds

* **T 3–12, D 3–15.** Here \(\epsilon=1-z^2\), \(z<0\), and the limit is along subcritical rates approaching onset. The desired asymptotic means that there are constants \(C,S,\epsilon_*>0\) valid simultaneously for all \(s=n\epsilon/2\ge S\) and all sufficiently close rates with \(0<\epsilon<\epsilon_*\). The error is relative. A fixed-mesh asymptotic with a mesh-dependent onset of accuracy would be insufficient. Section 337, Theorem 79, is used only after obtaining the signs. In particular its conclusion about a positive singularity is not an input to the moving-fold argument.
* **T 15–16, D 19.** Put \(h=\epsilon/2\), \(s_n=nh\), \(d=-\log(1-\epsilon)/\epsilon\), \(H=\pi/\epsilon\). The tilt factor before dividing by \(\epsilon\) in §352 is multiplicative in \(n\). Thus \(u_n=\epsilon(\widehat a_n,\widehat t_n)\) obeys ordinary Cauchy products with \(u_0=0\), and \(x_n=(-1)^n e^{-ds_n}=z^n\). The step in the shift is \(d\), while the sign change exchanges characters. In [§353](../paper/Transition99.tex) the equations have no mixed current and delayed products. Subtract the constant terms separately and let \(N_j\), \(j=0,1\), be the nonlinear remainders of the current and delayed maps. The forcing is \(N_0(u)+\mathcal X N_1(u)\) since \(\mathcal X\) respects multiplication. The formulas using \(S(B)=\int_0^1\cosh(vB)\,dv\) show uniform entire majorants on compact parameter sets away from \(\alpha=0\).
* **T 18, D 21–25.** Fix \(0<\eta<1/2\) small, then take \(\epsilon\) sufficiently small that \(h<\eta\). Section 359 gives \(|u_n|\le A\epsilon s_n^{-1/2}\) for \(s_n\le2\eta\). At \(s_n\ge\eta\) the compact interval \([-e^{-\eta},e^{-\eta}]\) stays away from both zeros of the limiting determinant in §353. Continuity gives one inverse bound \(K_\eta\) for the actual matrices there. No such bound is used for the degree-one divisor. The known segment has weighted sum at most \(2A\sqrt{\pi/\beta}\), by decreasing right-endpoint sums. Choose \(r_0\) small enough for the tail contraction and, if using the original proof, the multiplier absorption below. Choose \(\beta\) afterwards so that the known segment has norm at most \(r_0/2\). For a coefficient majorant \(P(r)=\sum_{k\ge2}p_k r^k\) of the two nonlinearities together, it suffices that \(K_\eta P(r_0)\le r_0/2\) and \(K_\eta P'(r_0)<1\). Prescribe the known segment throughout, giving an invariant closed subset of weighted \(\ell^1\). The unique fixed point has the original coefficients by forward substitution since every nonlinear slot has strictly smaller degree.
* **T 19–22, D 27–32.** In each term distribute \(s_n\) as the sum of its input arguments. With \(D_L=\max_{1\le n\le L}s_ne^{-\beta s_n}|u_n|\), each newly computed term at index \(L+1\) contributes at most \(K_\eta P'(r_0)D_L\) after summing over arities. The input supremum on the known part is at most \(A\epsilon\sqrt\eta\). This gives (D2) without assuming an infinite supremum is finite. At \(x\ge\beta+1\) the first moment sum is bounded by \(r_0\sup_{s\ge0}se^{-s}\). It is this slack and the weighted sum that bound the moment sum. The supremum in (D2) alone would not suffice.

### Expanding period and the original frequency argument

* **T 26–35, D 36–50.** A full period has length \(2\pi/h=4H\). Shifting by \(2iH\) multiplies the coefficient of order \(n\) by \((-1)^n\). Parseval for each component gives
\[
 \int_{-2H}^{2H}|(F^\epsilon_\pm)'(x+iv)|^2\,dv
 =4H\sum_{n\ge1}s_n^2 e^{-2xs_n}|u_n|^2
 \le 4H\,O(\epsilon)\,O(1)=O(1).
\]
The norms use ordinary length in \(v\). Normalizing the measure to have mass one would lose a factor in the final inversion.
* **T 37–42, D 52.** For \(g\in W^{2,1}(\mathbb R)\) take its continuous representative. The centered second difference at \(nh\) equals \(\int_{-h}^h(h-|w|)g''(nh+w)\,dw\). The translated tents add to \(h\). Hence the absolute differences sum to at most \(h\|g''\|_1\). The sampled sum with prefactor \(h\) is bounded by \(\|g\|_1+h\|g'\|_1\), and also by \(\pi^2\|g''\|_1/(4v^2)\) for \(0<|v|\le\pi/h\). Divide its periodic convolution kernel by \(2\pi\) with ordinary integration. Projection onto a parity uses the half-sum or half-difference with the translate by \(2H\). An \(L^1\) bound survives this projection even though pointwise decay about the origin of the full period need not.
* **T 44, D 54–56.** For the original proof one needs the small-block estimate (3) in [Grid-review100](Grid-review100.md), stronger than the annular statement of Theorem 85. The normalized continuum functions are analytic at zero by §365. After multiplying by \(s^2\), the worst power is \(s^{3/2}\), times the analytic factor and \(s^{\rho s}\). Both traces through the first derivative vanish at zero and the second derivative is integrable there. Zero extension introduces no boundary distribution. The first odd point has weight ratio \(\sqrt{\pi/2}\). The bound \(1+O(\epsilon/s_n)\) on this ratio is consistent there. After multiplying by \(s_n^2\), the odd weight mismatch costs \(O(\epsilon\sqrt{s_n})\) on the initial support, and the normalized discrepancy contributes \(O(\epsilon\log(e/\epsilon))\). Each spectral coefficient error thus costs \(O(\epsilon^2\log(e/\epsilon))\). Squaring, summing \(O(1/\epsilon)\) of them and multiplying by \(4H\) gives \(O(\epsilon^2\log^2(e/\epsilon))\). Taking a square root and passing to \(L^1\) costs the additional \(\sqrt{4H}\), as stated.
* **T 48–56, D 58–68.** Keep the two parity signs fixed when extending each multiplier, so the formula off the lattice has exponent \(e^{-d|s|}\) and no oscillation. First define the multiplier to be zero on \(|s|\le\eta\). Do not attempt to invert the singular matrix there. The smooth cutoff has all necessary vanishing derivatives at the join. For \(j=0\) remove the common limiting constant \(-M_\epsilon(0)^{-1}\) at both infinities and restore it as a constant operator. For \(j=1\) the limit is zero. Since \(1\le d<2\), the remainders and two derivatives have uniformly integrable bounds. The resulting multiplier norm can depend on \(\eta\) but is independent of \(r_0,\beta,\epsilon\). The chain rule gives
\[
 \|(N_j(F))''\|_1\le
 \sup_{\|w\|\le r_0}\|D^2N_j(w)\|
 \left(\|F'\|_2^2+r_0\|F''\|_1\right)
\]
using \(DN_j(0)=0\). Thus choosing \(r_0\) after \(\eta\) and before \(\beta\) justifies absorption. Finiteness at a fixed mesh follows from the exponential slack.

### Two frequency ranges and the analytic charts

* **T 58–63, D 72–77.** For bounded real strips to the right of \(\beta+1\), the far tail past \(L\) has absolute sum \(\le r_0e^{-L}\) and the initial portion through \(l\le\eta\) costs \(O(\sqrt l)\). Use a fresh \(l\downarrow0\) here, independently of the fixed \(\eta\) in the contraction. The finite middle converges by Theorem 84 on the parity grids of spacing \(\epsilon\). Approximate \(e^{-xs}f_i(s)\) there by steps on one common partition, uniformly over the bounded strip of \(x\). A step with constant \(a\) contributes at most \(2\epsilon |a|/|1-e^{-iv\epsilon}|\le\pi |a|/|v|\) for \(0<|v|\le H\). This proves (D4) in its stated order of limits. At \(v=2H\) there is a copy of the other character at zero, so the corresponding estimate over the entire period would generally fail.
* **T 65, D 79.** Since \(M_\epsilon(0)\) is uniformly invertible near the limiting rate, there is one analytic map \(\Phi_\epsilon\) sending the shifted pair to the small current pair in a common neighborhood of zero. The zero input maps to zero. For a finite number of steps one can ensure that every iterate stays within a prescribed smaller neighborhood by taking the initial values sufficiently small. The number is fixed before choosing the band threshold \(V\). For example, take \(\lceil2(\beta+1-c)\rceil+2\) strips of width \(1/2\) and bound initial real parts on \([\beta+1,\beta+4]\). Each new argument has shifted real part strictly inside the previous region. Include a fixed small extension past \(\pm H\) by exchanging characters on the initial strip. The equations propagate the exchange analytically. At each step the new derivatives are bounded by a constant times \(|F'|\) and \(|F''|+|F'|^2\) of the shifted pair. The finite number of steps preserves the needed integral norms. The same chain rule holds for \(J\).
* **T 69, D 81.** Start on the right and cover the bounded-height region on successively wider horizontal domains, with a small overlap in real part at each step. Use a fixed surplus in height on the initial compact set and decrease it by small amounts over finitely many steps. The limiting derivative with respect to the current pair is invertible in each regular chart. In [Infinity100](Infinity100.md), \(Q=CP\) has inverse norm below \(5/2\), \(\|P\|<3\) and the physical correction is \(<3\cdot10^{-17}\). The derivative perturbation in the preconditioned frame is \(<1\) by the Cauchy bounds of that proof. On the tiles the larger contraction ball in [Contour100](Contour100.md) gives the same invertibility. To make gluing precise, on a compact regular piece the inverse norms of the limiting current derivatives are bounded. By uniform continuity of the derivative, the map subtracting the limiting inverse times the perturbed residual contracts in a fixed small ball about each limiting root. Its displacement at the center tends uniformly to zero by convergence of the delayed data. The uniquely selected roots are uniformly close to the limiting ones. Nearby balls select identical roots on overlaps after shrinking the charts, hence give analytic functions there. This also identifies them with the solution on the previous strip. In the overlap with the high band, take the height large enough for both roots to be inside the uniform small-solution neighborhood. This reasoning uses compactness only after the height is fixed.
* **T 71–80, D 83–90.** In the final strip \(c=1.5\le\Re y\le2\) the shifted arguments have real parts at least 2.5. They are regular on both sides of the real axis. The upper and lower neighborhoods of the plus slit must be treated as two copies. They need not agree along the cut. At a regular point of the fold disk, elimination is reversible because \(2+\chi-T\ne0\), and the scalar derivative \(F_\zeta\ne0\) implies invertibility of the two-variable current derivative. Only the collision requires a new argument. Part II gives the explicit anchoring, uniqueness, signs and uniform square-root expansion. This method only needs convergence of holomorphic functions and their derivatives in the spatial variable. It does not assume analytic dependence on \(\epsilon\) at zero. The first derivative diverges at the collision in the original argument, so uniform derivative bounds there refer to the local square-root coordinate. The inversion line itself stays away from the collision.

### Extraction, exponential separation and signs

* **T 84–88, D 94.** For \(s=nh\) put \(Q=F^\epsilon_{+,f}+(-1)^nF^\epsilon_{-,f}\), with \(F^\epsilon_{\pm,f}\) the scalar observables. Its coefficient of degree \(k\) carries \(1+(-1)^{n+k}\). Over \([-H,H]\) the nonzero modes with \(k\ne n\) on this parity integrate to zero and the surviving factor is \(4H\epsilon=4\pi\). Also \(Q(y+2iH)=(-1)^nQ(y)\) at the band ends by the overlap construction. The phase \(e^{ys}\) contributes exactly the same sign. Consequently the horizontal integrals cancel in the rectangle. This equality uses integer order and would fail for an arbitrary interpolated \(s\).
* **T 90–95, D 96–101.** The positively oriented right side runs upwards. On the internal boundary the upper lip runs from \(c\) to \(\omega_\epsilon\), giving the difference \(2i\Im F^\epsilon_{+,f}\) there. Moving it to the other side gives the stated positive jump factor \(-\Im F^\epsilon_{+,f}\). The fold arc vanishes by boundedness and the two left segments are conjugates after parameterizing by height. At \(H\), \(e^{iHs}Q(c+iH)\) and \(e^{iHs}Q'(c+iH)\) are real by conjugation and the endpoint identity. After two integrations by parts the real upper integral therefore has only the zero-end contributions
\[
 -\frac{\Im Q(c+i0)}s+\frac{\Im Q'(c+i0)}{s^2}
 +\frac{1}{s^2}\Re\int_0^H e^{ivs}Q''(c+iv)\,dv .
\]
Here primes are complex derivatives. Both signs follow from \(dQ(c+iv)/dv=iQ'(c+iv)\). The uniform bound follows from the regular compact neighborhoods and the high-band argument. Part III gives a different estimate sufficient for the conclusion.
* **T 95–97, D 101–103.** On a fixed terminal interval \(0<u=\omega_\epsilon-x<r\), the jump is \(b_{f,\epsilon}\sqrt u+O(u^{3/2})\), with the leading coefficient bounded below. Integrating against \(e^{-su}\) and extending the leading term to infinity gives \(b_{f,\epsilon}\Gamma(3/2)s^{-3/2}\) with absolute error \(O(s^{-5/2})\), uniformly. The remaining slit and vertical line cost exponentially less since \(r\) is fixed and \(\inf(\omega_\epsilon-c)>0\) near onset. Division by \(2\pi\) gives \(1/(4\sqrt\pi)\). Choose one large fixed \(S\) before applying compact convergence through \(S\). For \(s\le2\) the discrete signs already follow from Theorem 84. For \(2\le s\le S\) there is a strictly positive minimum over both parities by Theorem 86. The equations of [§308](../paper/Cone97.tex) then give \(a_n=c(z^n)(t_n+[at]_n)>0\) inductively, and \(Y_n=(-X)_n>0\) by the positive chord coefficients and \(1-rz^n>0\).
* **T 99–106, D 107–114.** At fixed mesh, taking \(n\)th roots in (D1) gives \(e^{h\omega_\epsilon}\) for the tilted sequence. Undoing the tilt multiplies by \(\sqrt{2W/\epsilon}\exp(h(\rho\log(1/\epsilon)+b))\). Inverting gives the claimed radius and the linear expansion uses \(\epsilon\log^2(1/\epsilon)\to0\). The replacement of \(\omega_\epsilon\) by \(\omega\) is valid in this expansion through \(o(\epsilon)\). It is not justified in an exponential at arbitrarily large \(s\).

## II. Quantitative lemma for the moving branch point

Use \(y\) in the unit-shift coordinate here. For the physical series of D, write \(y_{\rm old}=d y\) and \(\widetilde F_\pm(y)=F^\epsilon_\pm(dy)\). Then the delay is exactly one and the fold is \(\widetilde\omega=\omega_\epsilon/d\). The local Taylor and jump coefficients below apply to the ordinary series of \(u_n\), without an additional density factor. With this convention the coefficient of the square root in the original coordinate has magnitude \(b_{f,\epsilon}=\widetilde b_f/\sqrt d\). A further change of tilt translating the argument translates the fold by the same coordinate change.

The exact normalization of the scalar residual is that of [Contour100](Contour100.md), lines 14–27 and 71–88. The second residual does **not** include a divisor \(\alpha^2\). Put
\[
 y_0=233/128,\qquad R_0=3/256,\qquad
 x_L=29/16,\qquad x_R=117/64 .
\]
Use the current coordinate \(T=.88+.05\zeta\), delayed width and center \(A',T'\) at \(y+1\) of the opposite character, and
\[
\begin{aligned}
 G&=(2-\chi)A'+(1+A')T',\\
 U&=r e^{\alpha T'}\big[\cosh(\alpha(1+A'))+
           \alpha(2+\chi-T')S(\alpha(1+A'))\big],\\
 A&=(T-G)/(2+\chi-T),\qquad B=\alpha(1+A),\\
 F(y,\zeta)&=e^{\alpha T}\big[\cosh B+\alpha(\chi-2-T)S(B)\big]-U,\\
 D(y,\zeta)&=J(A,T).
\end{aligned}
\]
Primes here denote shifted values. Use tildes for perturbations, including the actual parameters in the observables.

### Inputs and output

Assume the following bounds, which separate the local lemma from the continuation test outside the indentation.

1. The errors in the real parameters \(\alpha,\chi,r\) are at most \(10^{-100}\) each. On \(|y-y_0|\le .025\) the delayed pair is holomorphic on a neighborhood, real on the real axis and within \(10^{-100}\) in maximum norm of the limiting delayed pair. The old pair has modulus at most 1.36 in each coordinate by the auxiliary disk at \(y_0+1\) of radius \(1/8\).
2. The perturbed outer continuation is real at \(x_R\) with \(.839<\widetilde T(x_R)<.88\), and the delayed data in the overlapping charts represent the same analytic functions. The regular upper region and the conjugate lower region cover their portions outside the indentation as in [the continuation audit](Axis-review101.md).

Then there is a unique collision in \(|y-y_0|\le R_0,\ |\zeta|\le1\). It is real, with
\[
 y_0<\widetilde\omega<y_0+.002,\qquad
 |\widetilde\omega-\omega|<10^{-82}.
\]
The upper jumps \(\widetilde B_f(x)=-\Im\widetilde F_{+,f}(x+i0)\) are strictly positive on \([x_L,\widetilde\omega)\). In particular
\[
 \boxed{\ \widetilde B_t(x)>.0049,\qquad
           \widetilde B_J(x)>.0154\quad(x_L\le x\le y_0).\ }
 \tag{M1}
\]
Extend each jump by zero on the real interval from its collision to \(x_R\). On \([x_L,x_R]\) their differences from the corresponding limiting jumps are below \(10^{-31}\).

### Perturbation bounds

On \(|y-y_0|\le .02,\ |\zeta|\le2\) one has \(|T|\le.98\). Interpolate between the two sets of five input coordinates \((\alpha,\chi,r,A',T')\) and allow a complex perturbation of radius .01 in each of these coordinates. Throughout this enlarged set,
\[
 .9<|\alpha|<1.1,\quad |\chi|<.8,\quad\Re\chi>.6,\quad
 |r|<.1,\quad |A'|,|T'|<1.4 .
\]
The bounds on the limiting parameters follow from \(.95<\alpha_c<.97\), \(\chi=\tanh\alpha_c\), \(r=e^{-4\alpha_c}\). Thus \(|G|<7.28\), \(|2+\chi-T|>1.62\), \(|A|<5.1\), \(|B|<7\). The estimates \(|S(w)|,|\cosh w|\le e^{|w|}\) give \(|F|,|D|<10^8\) by direct substitution in the displayed equations and §353. Cauchy gives at most \(10^{10}\) for each input derivative. Integration along the line of inputs bounds \(|\Delta F|,|\Delta D|\) by \(5\cdot10^{-90}\). On shrinking to \(|y-y_0|\le R_0,\ |\zeta|\le1\), another Cauchy estimate gives
\[
 \max\big\{|\Delta F|,|\Delta D|,|\Delta F_\zeta|,
                 |\Delta F_y|,|\Delta D_\zeta|\big\}\le\delta,
 \qquad \delta=10^{-84}.
 \tag{M2}
\]
The same conclusions below apply if (M2) and the indicated enlarged-domain bound for \(D\) are established directly. In particular real-axis error alone would be insufficient to control the derivative of the stationary value.

### Counts, matching and the real minimum

From the certified unperturbed estimates in Contour100, with \(\Re q>.006\), \(|q|<.0062\), the following inequalities hold for either set of data on the smaller closed bidisk. I suppress tildes temporarily.
\[
 |F-q\zeta^2|<.00281,\qquad
 |F_\zeta-2q\zeta|<.00261,\qquad
 \Re F_y<-.098,\qquad \Re D_\zeta>.158 .
\]
On \(|\zeta|=.04\) the second error is \(<.00037\). Rouché gives two roots of \(F\) with multiplicity in \(|\zeta|<1\) and exactly one root of \(F_\zeta\) there, simple and inside \(|\zeta|<.04\). Both roots of \(F\) have modulus below .69 since \(.00281/.006<.69^2\). Cauchy's bound on \(F_\zeta-2q\zeta\) gives
\[
 .003<\Re F_{\zeta\zeta}\le |F_{\zeta\zeta}|<.022
 \quad (|\zeta|\le.7),
 \tag{M3}
\]
using \(.00261/.3=.0087\).

The stationary point \(\zeta_c(y)\) is holomorphic by uniqueness and simplicity. For real \(y\) it is real by conjugation and a minimum on \([-1,1]\) by (M3) and the absence of any other stationary point. The stationary value \(m(y)=F(y,\zeta_c(y))\) has \(m'(y)=F_y(y,\zeta_c(y))\). The bound on its real part gives injectivity on the entire parameter disk by integrating along straight segments. At \(y_0\), using the old constant and nonconstant bounds on \(|\zeta|\le.04\), one has
\[
 .000107<m(y_0)<.000156 .
\]
In particular \(m(y_0+.002)<0\). The only collision occurs at the real zero of \(m\), and is simple in the parameter. For real parameters the minima of the two functions on the same real interval differ by at most \(\delta\). Thus \(|\widetilde\omega-\omega|\le\delta/.098<10^{-82}\). This comparison avoids division by the zero derivative at the colliding root.

At \(x_R\), every real \(|\zeta|\le.04\) satisfies \(F(x_R,\zeta)<.000156-.098/128<0\). Since \(F\) is positive at \(\pm1\) on the real parameter segment, the two roots there are on opposite sides of \([-.04,.04]\). The anchored transform has \(-.82<\zeta<0\) and therefore is the smaller root. The first equation reconstructs \(A\) with a nonvanishing denominator. Away from the collision the two simple roots remain inside \(|\zeta|<.69\), so they continue analytically in the slit disk by the implicit function theorem and simple connectivity. The old indentation is strictly inside this disk since \(\sqrt2/128<3/256\). The overlap of the upper disk with the upper outer region around that indentation is connected via the strip above its top. Thus identification at \(x_R\) selects the upper branch on that overlap. Conjugation selects the lower branch. All real points between the moving collision and \(x_R\) have the same upper and lower values even if the collision moves past the old tip.

### An analytic chart of uniform size

To justify the uniform \(O\)-term in (D5), factor
\[
 F(y,\zeta)=m(y)+(\zeta-\zeta_c(y))^2 L(y,\zeta),\qquad
 L=\int_0^1(1-v)F_{\zeta\zeta}
        (y,\zeta_c(y)+v(\zeta-\zeta_c(y)))\,dv .
\]
On \(|\zeta|\le.7\), \(\Re L>.0015\), \(|L|<.011\). In each such formula write \(\omega_*\) for the relevant collision, either \(\omega\) or \(\widetilde\omega\). Put \(M(y)=-m(y)/(y-\omega_*)\) with its removable value, so \(\Re M>.098\). A bound for \(M\) follows from \(|m|<.003\) on the full parameter disk. On \(|y-\omega_*|\le.002\) there is room for Cauchy radius .005, hence \(|M|\le .6\). Use the analytic square roots positive on the real axis. For \(|p|\le .02\), \(y=\omega_*+p^2\), solve
\[
 (\zeta-\zeta_c(y))\sqrt{L(y,\zeta)}=-p\sqrt{M(y)} .
 \tag{M4}
\]
On \(|\zeta-\zeta_c(y)|=.5\) the modulus of the left side is at least \(.5\sqrt{.0015}>.02\sqrt{.6}\). Rouché gives one simple solution inside, holomorphic in \(p\), taking the smaller real value for small positive \(p\). It obeys \(|\zeta|<.54\) throughout. This supplies a definite common Taylor disk. The coefficients of the scalar observables there are bounded by \(10^8(.02)^{-j}\) by Cauchy. On \(|p|\le.01\), the part of degree at least three costs at most \(2\cdot10^8(.02)^{-3}|p|^3\). These bounds are deliberately loose.

At \(p=0\) the derivative of \(\zeta\) in (M4) is \(-\sqrt{-2F_y/F_{\zeta\zeta}}\), strictly negative. Multiplication by .05 for \(t\) and by \(D_\zeta\) for \(J\) gives negative linear coefficients of magnitudes
\[
 b_{t,*}>.05\sqrt{2\cdot.098/.022}>.149,\qquad
 b_{J,*}>.158\sqrt{2\cdot.098/.022}>.471 .
\]
The coefficients are real and vary continuously under convergence of the analytic data. For the upper lip \(p=i\sqrt{\omega_*-x}\), the quadratic term is real and the cubic remainder gives (D5) on a fixed segment of length \(10^{-4}\). This argument proves the needed bounded-coefficient assertion in a rescaled Taylor coordinate.

### Sign and size of the jump

For \(x<\omega_*\) in the real disk the stationary minimum is positive. The two roots are then nonreal conjugates and remain distinct. The upper branch has negative imaginary part initially by (M4), hence on the entire segment. Write its value as \(u-iv\) with \(v>0\). Integrating \(D_\zeta\) vertically gives \(-\Im D(x,u-iv)>.158v\). On \([x_L,y_0]\), \(F(x,u)\ge m(x)\ge m(y_0)>.000107\). Taylor's formula along the vertical segment from \(u\) to the root has a purely imaginary first-order term. The real part and (M3) imply
\[
 .000107< F(x,u) \le .011 v^2,\qquad
 v>\sqrt{.000107/.011}>.098 .
\]
Thus \(-\Im T=.05v>.0049\) and \(-\Im D>.158v>.0154\), proving (M1).

For an additional comparison, write \(z_1,z_2\) for the two old roots at a real \(x\). If \(Z\) is a new root, division at the old zeros gives
\[
 |F(x,Z)|\ \ge\ .0015\,|Z-z_1|\,|Z-z_2|.
\]
Indeed the second divided difference of a holomorphic function is the integral of its second derivative on the standard two-simplex at convex combinations of the three nodes, with simplex area \(1/2\). This identity also follows by integrating the first-difference formula along a second segment, and extends continuously to repeated nodes. Use (M3) on the convex disk. If the old and new upper roots are nonreal, the new one is closer to the old lower-half-plane root than to its conjugate, so their distance is at most \(\sqrt{\delta/.0015}<26\cdot10^{-42}\). If only one pair is nonreal, apply the argument with the real pair as reference to bound the imaginary part of the other root by this same quantity. For \(D\) use \(|D_\zeta|\le10^8\) on \(|\zeta|\le.7\) by the enlarged-domain estimate and Cauchy, plus (M2) when changing the data. If both pairs are real both jumps vanish. This gives the stated uniform jump comparison, including the short interval between the two endpoints.

## III. A second proof avoiding (D3) and Theorem 85

There is a shorter path to the uniform tail when only (D1) and the signs are needed. It uses the compact grid convergence and initial size bound of Theorem 84, the regular continuation and the moving collision. It bypasses the normalized grid rate, the smooth multiplier and both integrations by parts on the moving frequency interval. It does not prove (D3) itself.

Work first in the original coordinates \(s_n=n\epsilon/2\), with shift \(d\) as in Part I. Fix \(c=1.5\) and choose an integer \(N\) so large that \(x_*=c+Nd\ge\beta+1\) for all sufficiently small \(\epsilon\). For \(v\in[-H,H]\), define the vector
\[
 W_\pm(v)=F^\epsilon_\pm(x_*+iv),\qquad
 w_n=e^{-x_*s_n}u_n,\qquad a_n^*=\|w_n\|_\infty .
\]
Use uniform constants \(A,K,M\) with
\[
 \sum_n a_n^*\le M,\qquad s_n a_n^*\le K\epsilon,\qquad
 a_n^*\le A\epsilon/\sqrt{s_n}\quad (s_n\le\eta).
\]
These follow from T 18–22 and the initial block of Theorem 84. Set \(L=8A^2+2KM/\eta\).

### A uniform fourth moment

The convolution majorant satisfies
\[
 \|(a^*)^{*2}\|_\infty\le L\epsilon,\qquad
 \|(a^*)^{*2}\|_1\le M^2.
 \tag{P1}
\]
Indeed the portion with both indices small is at most
\(2A^2\epsilon\sum_{k=1}^{n-1}[k(n-k)]^{-1/2}\le8A^2\epsilon\), splitting at the midpoint. In the other portion take \(K\epsilon/\eta\) for either large slot and sum the other. This also gives \(\|(a^*)^{*j}\|_\infty\le L\epsilon M^{j-2}\) for \(j\ge2\). By Parseval on each squared coordinate and the half-period exchange,
\[
 \int_{-H}^H \big(\|W_+(v)\|_\infty^4+\|W_-(v)\|_\infty^4\big)\,dv
 \le 8\pi L M^2 .
 \tag{P2}
\]
In detail, the pair of integrals for one coordinate is its full-period integral. The squared series has coefficient \(\ell^2\) norm squared at most \(L\epsilon M^2\), and \(4H\epsilon=4\pi\). Taking the maximum over two coordinates costs at most their sum. An attempted second-moment estimate on the undifferentiated input can incur a logarithmic loss at zero. Squaring before Parseval eliminates that loss.

### High frequencies via an analytic function of the distant pair

Let \(f\) be either scalar observable with its constant removed, and let \(G_\epsilon\) be the composition of that observable with \(N\) copies of the current solution map \(\Phi_\epsilon\) of T 65. Since \(N\) is fixed and \(\Phi_\epsilon(0)=0\), choose a common closed polydisk of radius \(R>0\) on which these maps are defined and \(|G_\epsilon|\le B_0\). No whole-period assertion about the small solution is needed. By (D4), on \(V\le|v|\le H\) for a fixed large \(V\), \(\|W_\pm(v)\|_\infty\le R/2\) and
\[
 F^\epsilon_{\pm,f}(c+iv)=
 G_\epsilon\big(W_{\pm(-1)^N}(v)\big).
\]
This is the already identified continuation in §377, with the opposite character used at every step.

Let \(P_\epsilon\) be the Taylor polynomial of \(G_\epsilon\) through degree three. It has zero constant and the sum of the absolute coefficients in degree \(j\) is at most \((j+1)B_0/R^j\). Applying one-variable Cauchy along a radial line gives
\[
 |G_\epsilon(w)-P_\epsilon(w)|\le2B_0 R^{-4}\|w\|_\infty^4,\qquad
 \|w\|_\infty\le R/2.
\]
The polynomial is globally defined even where the small analytic solution need not exist. Put
\[
 B_P=B_0\sum_{j=1}^3(j+1)(M/R)^j,\qquad
 L_P=B_0\left(\frac{2K}{R}+
             L\left(\frac3{R^2}+\frac{4M}{R^3}\right)\right).
\]
Its values on \(W_\pm\) are bounded by \(B_P\). For \(s_n\ge1\) its \(n\)th coefficient on \(W_+\) is bounded in modulus by \(\epsilon L_P\), by (P1) for the nonlinear terms and \(a_n^*\le K\epsilon\) for the linear part.

Integrate the corresponding polynomial combination of both characters over the **entire** band first. As at T 84–88 this extracts the \(n\)th coefficient, now multiplied by \((-1)^{Nn}\) from the \(N\) swaps. Conjugation halves the full integral to yield the real integral on \(0\le v\le H\). Its magnitude is at most \(2\pi L_P\). On the compact middle band \(0\le v\le V\), bound the difference from the actual solution by \(2(B_P+B_c)\), with \(B_c\) a common bound for either continued scalar on that band. On the high band integrate the Taylor remainder using (P2) and conjugation. Altogether
\[
 \left|\Re\int_0^H e^{ivs_n}
 \big(F^\epsilon_{+,f}+(-1)^n F^\epsilon_{-,f}\big)(c+iv)\,dv\right|
 \le 2\pi L_P+2V(B_P+B_c)+8\pi B_0R^{-4}LM^2 .
 \tag{P3}
\]
This is uniform in \(s_n\ge1\). Since \(c\) remains strictly below the fold, even this \(O(1)\) bound gives an exponentially smaller vertical contribution than the leading term. The rest of the proof of Theorem 87 is unchanged. In particular a failure in a proposed quantitative form of Theorem 85 would not by itself undermine the qualitative onset conclusion.

### Two quantitative uses

**A tail test.** In coordinates with shift one, if the band length is \(H=\pi/\tau\), the coefficient integral uses series coefficients \(w_n\) and the physical variables are \(s_n=n\tau/2\). Use \(\tau\) in place of \(\epsilon\) in (P1)–(P3), including the sampling bounds. Taking \(\tau=-\log(1-\epsilon)\) with the old series units replaces the positive normalization \(\widehat f_n\) by \(\epsilon\widehat f_n/\tau\). The sign is unchanged. If the jump is nonnegative on \([1.5,x_L]\), (M1) gives a lower contribution \((.004/128)e^{(29/16)s}\) on the short interval alone. For a bound \(C_v\) on the absolute vertical integral as in (P3), strict positivity follows whenever
\[
 s\ge1,\qquad e^{(5/16)s}>32000 C_v .
 \tag{P4}
\]
This sufficient test can be very conservative. It uses the interval of length \(1/128\), not an estimate at a single point.

**Comparison of remainders.** A higher-degree subtraction is useful when comparing the discrete and continuous transforms quantitatively. For any two analytic maps \(G_1,G_2\) with suprema at most \(B_0\) on the polydisk of radius \(R\), let \(E_i\) be the remainder after degree **four** and \(\Delta=\sup|G_1-G_2|\) on the polydisk. For inputs \(w,z\) with \(m=\max(\|w\|_\infty,\|z\|_\infty)\le R/2\),
\[
 |E_1(w)-E_2(z)|
 \le 88 B_0 R^{-5}m^4\|w-z\|_\infty+2\Delta R^{-5}m^5 .
 \tag{P5}
\]
Indeed sum the differentiated homogeneous terms using
\(\sum_{j\ge5}j(j+1)2^{-(j-5)}=88\) and use the radial Cauchy bound for the difference of the maps. Thus a uniform input discrepancy on a possibly very long high-frequency band multiplies the fourth-moment bound, independent of the band length. In the continuum an input bounded by \(C|v|^{-1/2}\) above \(H\) contributes at most \(4B_0 C^5 H^{-3/2}/(3R^5)\) per omitted ray of this remainder if \(CH^{-1/2}\le R/2\). The low polynomial and the compact middle must still be compared separately. A bound at the origin of frequency alone cannot replace the uniform input discrepancy.

## IV. Explicit relative remainder after the effective sign theorem

This corollary uses the completed argument of [Effective101, §6](Effective101.md), in particular its vertical estimate. It is **subsequent** to that argument. None of the sign tests above use this corollary.

Use the rate interval and unit-shift normalization there. With \(S=dn\epsilon/2\), \(f=t,J\), write \(\widetilde b_f\) for the positive magnitude of the linear coefficient in (M4) after applying the scalar observable. Then
\[
 \boxed{\displaystyle
 \frac{\widehat f_n}{d}
 = \frac{\widetilde b_f}{4\sqrt\pi} e^{\widetilde\omega S}S^{-3/2}(1+E),
 \qquad |E|<\frac{10^{10}}{S}\quad (S\ge200).}
 \tag{M5}
\]
Equivalently, with \(s=n\epsilon/2\), the coefficients in (D1) are \(\omega_\epsilon=d\widetilde\omega\), \(b_{f,\epsilon}=\widetilde b_f/\sqrt d\), and the same relative bound is at most \(10^{10}/s\). This is a uniform error constant. At moderate \(S\) the direct sign certificate is much stronger.

For the proof, tighten the bound on the observables in the Taylor disk of (M4). There \(|\zeta|<.54\), \(|T|<.91\), \(|G|\le1.21\) by the original bound 1.2 on the parameter disk and the input perturbation in Part II. Hence \(|A|\le(.91+1.21)/(2+.6-.91)<1.36\). This same bound 1.36 for both coordinates holds along the short slit using \(|\zeta|<.69\), and on its remaining part by the tile bounds of [Axis-review101, Part IV](Axis-review101.md). For the short slit one may directly use \((.915+1.21)/(2+.6-.915)<1.36\). With \(|1+A|\le2.36\), \(|\chi-T|\le2.16\), \(.95<\alpha<1\), the expression in §353 has modulus at most
\[
 e^{2.36}\left(2.36^2+2.16^2+4+4\cdot2.16/.95\right)<10^3 .
\]
Use the total observable for Taylor bounds since the subtracted real constant has no jump and no positive Taylor degrees. Both observables are therefore bounded by \(10^3\) in this disk and their jumps are bounded by \(10^3\) throughout the slit. Put \(u=\widetilde\omega-x\). Cauchy in \(|p|\le.02\), retaining only the odd terms in the imaginary part, gives
\[
 |\widetilde B_f(x)-\widetilde b_f\sqrt u|
 \le 2\cdot10^3(.02)^{-3}u^{3/2}
 =2.5\cdot10^8 u^{3/2}
 \quad(0\le u\le10^{-4}).
\]
By Part II, \(\widetilde b_f>.149\), so \(\widetilde b_f\Gamma(3/2)>.1\).

Divide the inversion identity in Effective101 §6 by \(e^{\widetilde\omega S}\widetilde b_f\Gamma(3/2)S^{-3/2}\). The error over the terminal segment is at most \(2.5\cdot10^8(3/2)/(.149 S)<3\cdot10^9/S\). The rest of the slit contributes at most \(10^4\sqrt S\, e^{-10^{-4}S}\), by integrating \(10^3e^{-Su}\) from \(10^{-4}\) to infinity. Extending the leading gamma integral to infinity costs at most \(2^{3/2}e^{-S/20000}\), retaining half of the exponent in the integral. The vertical contribution is at most \(10^{11} S^{3/2}e^{-.32S}\), since \(\widetilde\omega-c>.32\) and the vertical term costs at most \(10^{10}e^{cS}\).

Multiply these last three bounds by \(S\). The first has maximum \(10^4(15000)^{3/2} e^{-3/2}<5\cdot10^9\), the second has maximum \(2^{3/2}\cdot20000/e<6\cdot10^4\), and the third decreases on \(S\ge200\) from a value below one. Summing with the terminal error proves (M5).
