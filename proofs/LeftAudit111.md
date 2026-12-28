# The left passage, an incoming strip at the cycle and two logarithmic germs

Research argument for independent review. Uses the gauge, critical branch and folds of Sections 420 and 478–480, the fixed corrected chart of Chart110, the two oriented junctions of Jump109 and the notation of Negative110 (the edition copy). Only the last coefficient extraction uses continuation around the rest of the circle, for example Theorem 129. The negative radial assertion and the two local slit arguments are independent of that lower bound.

## I. Checking the negative ray

**Shooting at the cycle.** The slow coordinate in Chart110, Part 4, has unit coefficient on an incoming common translation and an error with a full factor \(V\). Indeed \(V(X)=X'V\) and the residual carries two factors of \(V\) before normalization. At \(V=0\) the exact pullback in the scaled coordinates is \((d,r(h)X'(s)^2b)\), since the flow fixes that root. Throughout a small polydisk the derivative norm of the pullback in max norm is at most \(1+C|V(s)|\), the fast row sum is below \(1/3\), and its discrepancy on \((d,0)\) is bounded by \(C|V(s)||s|^{K-1}\). This suffices for uniform product bounds, convergence of the right-end limits, and a vanishing fast correction at left infinity. To see the last fact bound the fast variable by the geometric convolution of this source with \(3^{-j}\), which tends to zero when the source tends to zero. Local holomorphy follows by uniform convergence on compact parameter sets. Taking the terminal time at the right distinguishes solutions with the same limiting *state* at the cycle.

The formal difference of the exact chart and its corrected reference is divisible by \(s^{K+1}(h+s^2)\). After dividing by \(V\), the normalized inverse has an invertible constant Jacobian. The pullback equation for the formal corrections follows by composition and cancellation in the formal integral domain. On \(h=-q^2\), solve the fast equation twice. Its multiplier has constant \(r_0^2\ne1\), forcing zero, while the two slow values agree. Every monomial of weight \(j\) becomes a multiple of \(q^j\), so **each** weighted homogeneous part retains these properties. Finite weighted truncation therefore gives exact zero residual at \(s=\pm q\), as well as \(s=0\). Divide by \(s\) and then by \(h+s^2\) in analytic coordinates. Since the leading weighted part of \(V\) has weight three, a residual of order \(L+1\) has quotient of order at least \(L-2\). Summing by (N5) costs \(O_{p,L}(|h|^{(L-1)/2})\). The derivative of the mean in terminal time is \(1+O_p(\sqrt{|h|})\) by Cauchy on a smaller fixed disk, so the same bound holds for the shooting error. This proves the normalization used in (N6). At the short terminal site the fixed prefix of any prescribed length is legitimate by Section 479, taking finitely many extra individual coefficients before applying its geometric estimate. The distance \(N\asymp y=|h|^{-1}\), \(|h N|<4.8\), keeps the scaled quotient clear of its first zero. Along each exterior track the fixed corrections are bounded by the product and summable weights. Common transport from \(N\) down to the regular collar costs at most a fixed polynomial as in Passage109, Part 6. Thus the residual at each desired algebraic order follows by choosing \(L\) sufficiently large first. The fold residual is simple in the position after stationarity with delayed data fixed. This proves the required equality of Taylor germs by (N6).

**Precise logarithms.** For \(a=h/(1+h\sigma)\) and \(Q'=2\pi i/a\), write \(Y=Q'/2+x\). At \(x=0\) the right log of \(u\) is \(-\log(-h)+\log2+o(1)\). The left log of \(U\) is \(-\log(-h)-i\pi+\log(1+e^{-i\pi h\sigma})+o(1)\). Adding \(hQ'/2=i\pi(1+h\sigma)\) makes the two logs agree within \(o(1)\). Their roots coincide by local contraction, hence the equality of logs is exact. At \(x<0\) the exponential in \(U_0\) is \(e^{-hx-i\pi h\sigma}\). It tends to zero since \(\Re h<0\). The reflected connection has the same initial value at \(x=0\) by the right formula, so uniqueness of flow identifies the full conjugate even though the half-period label has changed. The periodic mean is the same for either character and the selected terminal time respects conjugation.

For \(h=(-p+i\beta)/y\), write \(a=(-p'+i\beta')/y'\) as in Negative110. On the right, \(Z=Y-Q'=x+it\), the phase of \(\partial_x P_0\) is \((\beta'x-p't)/y'\). Its sine is negative at the left end. The minima of \(\Im P_0\) are at phases \(2\pi j,\ j\ge0\), with values \(\beta'y'(1-\exp(-(t/y'+2\pi j p')/\beta'))\). On the left, \(Y=x-it\), the derivative phase for \(P\) is \(-(\beta x+p t)/y\). At \((\beta x+p t)/y=2\pi j,\ j\le0\), the maxima have values \(-\beta y(1-\exp((2\pi j p-t/y)/\beta))\). At \(x=4.8y\) the estimate follows directly from
\[
 \Im P/y=-\beta(1-R\cos\theta)-p R\sin\theta,\qquad
 R=e^{(px-\beta t)/y},\quad \theta=(\beta x+p t)/y.
\]
These signs put the critical logs on opposite sides. At the common slab the sum \(hY+\log U\) has imaginary part close to \(3\pi/4\) with no extra \(2\pi\). Here one uses \(|\Im Y|\le W=2\pi p y+O(1)\). In particular the character is unchanged when removing \(Q'\) on the right. The right-sector positive return of Passage109 uses \(2\pi i/h\) in the \(U\) frame and flips the character. The two operations cannot be interchanged.

**Spatial estimates.** The displayed lower bounds for \(P,P_0\) in Negative110, together with compactness of the scaled exponential quotient up to distance \(2y\), give the generator bounds there. Outside that distance use exponential decay of \(1+hu\) at right infinity, and of \(s\) at left infinity. The estimates of (N7) follow from a summand \(O((1+|Z|)^{-1-K/2})\) or its left analogue and an outer geometric tail. A fixed-chart column change at the incoming right probe costs at most \(O_p(y^{-K/2})\) in time from the fast variable by the separated geometric convolution. At the short left input retain the larger \(O_p(y^{-(K-2)/2})\) bound after division by \(V\). Neither cost is exponential, which is why (N8) must be computed after projection onto the growing-degree chart.

On the common slab the bound \(|\sin\Im(hY)|>.99\) suffices even where \(\Re hY\) is negative. The squared ratio under the Section 479 circle with \(c_*^2=2\) is then below \(3/4\). On the lower left edge use \(\Re hY\ge\beta-4.8p\), giving an even larger denominator. A defect bounded by \(C e^{-\kappa_0 y}(\sqrt m|s|)^4\) sums there after division by \(|V|\asymp_p |s|/y\), since \(|s|\le C_p y^{-1/2} e^{p x/(2y)}\). The high-chart fast gain on the slab can be chosen \(1/2\) by the limiting transverse projection. The remaining time inversion costs only \(O(y^{3/2})\) once at the probe. The rate \(\kappa=.01>Ap\) works for fixed \(0<p<10^{-4}\). This proves the precise almost-period errors (N8). The width \(y^{1/4}\) finite central cut of (N9) freezes **translated** sites, so its Cauchy comparison \(O(y^{-1/2})\) is valid. Parts II–IV below further replace this cut by a linear-length cut.

**Mean at the probe.** In (N12) the two left chains use the same translated frame after shifting the base by \(D_\chi(Y)\). The identity
\[
 \mathcal Z(s(Y),d,b)=\mathcal Z(s(Y+\Delta),d-\Delta,b)
\]
is exact by the flow law, including the fast scaling. Only the transverse difference costs \(O_p(y^{3/2} e^{-\kappa y})\). At the middle height the mean of the left limit is zero exactly by the shooting choice and periodicity. Put \(E=e^{-i\pi Q'}\), \(v=|E|^{1/2}\). Integrating the unmodified cotangent kernel on width two gives half of each boundary mean. Side errors cost \(O_p(y e^{-\kappa y})\). This first gives \(D_\chi=\mu_\chi+O_p(v), S_\chi=O_p(v)\) there, with their derivatives on bounded smaller neighborhoods. Thus \(\mu_\chi=O_p(v)\) by (N12). The mean of \(S_\chi\) is exponentially small by its lower side. The constant of \(D_\chi\) paired with \(S_\chi'\) costs only the endpoint difference. The product of the opposite modes is
\[
 (-i\pi)\chi^2 c_1\overline{c_1}
              e^{-i\pi Y} e^{i\pi(Y-Q')}=-i\pi |c_1|^2 E .
\]
The Taylor remainder is \(O_p(v^3)\). Hence \(\mu_\chi=+i\pi |c_1|^2E+O_p(v^2 y^{-1/2})\). At the fold the character and integer phase cancel. The sign of the scalar shift is positive because \(\Omega_- -\Omega_m=-D_\chi+\text{error}\) and \(F_- -P_m=-h(\Omega_- -\Omega_m)/2\). The upper edge of the left annulus runs outward, contributing \(+1/(2\pi i)\) times the integral in (N14) after reversing the limits in \(y\). Its reflection has the opposite angular sign. The net coefficient of \(\log d\) is indeed
\[
 \lambda_-=-\frac{e^{A(\rho_c-1/2)}}{2\pi}
     \Im\{\overline{c_1}e^{i\pi\omega}+i\pi |c_1|^2\}>0 .
\]
Here \(\rho_c=\sigma(0)>1.88\), \(A=2\pi^2\), and \(-.07856<\Im(\overline{c_1}e^{i\pi\omega})<-.07854\) while \(\pi|c_1|^2<.04\). In particular \(\lambda_->10^9\). The huge ratio to \(K=-\lambda_+\) is due to the corrected period. The value of \(p\) is fixed before passing to \(y\to\infty\).


## II. A central map on a mesh disk of radius proportional to inverse length

The order of the fixed chart is denoted by \(K=60\) in the estimates for the chart. In the endpoint amplitudes and in Part VI the constant \(K=-\lambda_+\) retains the convention of Theorem 130.

The aim is to replace the \(O(y^{-1/2})\) discrepancies of both critical harmonics by exponentially small errors relative to *analytic approximants*. The constants in this part may depend on \(p\) and a sufficiently large fixed clearance \(H\). Write \(O_{\rm e}(n)\) for any \(O(Ce^{-\nu n})\) with some \(C,\nu>0\), allowing the exponent to decrease a finite number of times. This notation never licenses division by an independently specified exponential without a rate comparison.

Use the corrected fixed frame of Chart110 with \(K=60\). In the central comparison let \(w\) have \(-6\le\Re w\le 6\) and \(|\Im w\mp H|\le2\) for either sign. For sites \(Z=w+j,\ -n-4\le j\le n+4\), the scalar \(u\) solves (N3) with \(Y=Z\), using the local log near the critical branch. Both (N3) and (N4) give the same continuation here, with \(\log U=\log u-h Z\). For \(|h|\le b/n\) with \(b>0\) sufficiently small the estimates are
\[
 |u|\asymp |Z|,\quad |s|\asymp |Z|^{-1/2},\quad |V(s)|\asymp |Z|^{-3/2}.
\]
For a direct proof, take \(|u-Z|\le |Z|/4\) and the log continued from \(Z\). On this disk
\[
 \left|\frac{e^{a(Z+\sigma\log u)}-1}{h}-Z\right|
       \le C\{\log(2|Z|)+b|Z|\},\qquad
 \left|\frac{a\sigma}{hu} e^{a(Z+\sigma\log u)}\right|
       \le C/|Z|.
\]
Choose \(H\) large and \(b\) small to obtain strict contraction. The log is local on this moving disk and need not avoid the global principal cut. For overlapping sites it is continuous along the horizontal segment, because the starting logs of \(Z\) are. The unit flow follows by differentiation. Since \(|hu|<1/2\) after decreasing \(b\), the lower bound for \(V\) follows. The same argument on slightly larger domains gives holomorphy. At the actual ray, on these central sites the logs agree with the outer coordinate by continuation from bounded \(Z\), starting at \(Z=\pm iH\). In particular on the right negative return the variable is \(Z=Y-Q'\) without a sign flip. On the positive return the variable is \(Z=Y-2\pi i/h\) with the sign flip.

Let \(M_n=\lfloor\alpha n\rfloor\) with an arbitrarily small fixed \(0<\alpha<1\), to be restricted further below. Use \(f_{M_n,h}\) for input at \(w+n\) and output at \(w-n\), with the critical transverse vector \(e_f\). Start with zero high-chart displacement and fast correction at \(w+n\), propagate by the exact \(H_h\) to \(w-n\), then project to
\[
 f_{M_n,h}(s_{\chi(-1)^n}(w-n+d))+e_f B .
\]
Denote the resulting time \(d\) by \(T_{n,\chi}(w,h)\). Here \(\chi\) is the character at \(w\) and it changes at each step. There is no projection singularity on the indicated disks. Indeed the sum of \(|V|\) is \(O(H^{-1/2})\), and the fixed-frame source and derivative bounds from Part I hold on every subinterval. At either end the difference from the fixed chart at zero corrections is \(O(n^{-(K+1)/2})\), by the uniform fixed prefix in Section 479, once the end ratio is strictly inside the high circle. Conversion to the fixed frame costs \(O(n^{3/2})\) yielding \(O(n^{-(K-2)/2})\) corrections. Conversely, at all outer sites \(n/2\le|j|\le n+4\), the time projection is regular for small bounded fixed corrections. To see this subtract \(f_M(s)\) and divide the state difference by \(V(s)\) *at the site*, with scaled fast variable \(B/V(s)\). The derivative columns at zero are \(f_M'(s),e_f\), uniformly transverse by the limiting columns. The derivatives stay uniformly bounded on fixed smaller displacement disks by \(V(\Phi_d s)/V(s)=\Phi_d'(s)\), and the fixed-frame change of basis is uniformly bounded. This yields uniform product bounds in the fixed frame and bounded holomorphic \(T_{n,\chi}\) on \(|h|\le b/n\).

The high-chart estimates used here and below are as follows. For \(|h|\le b/n\) and \(|s|\le C_0/\sqrt n\), with fixed \(C_0\) and sufficiently small \(\alpha\), both \(f_{M_n,h}\) and \(f_{M_n+1,h}\) are on strict inner circles with spare margin for \(X_h(s)\), bounded translations, and Cauchy derivatives. This follows from \(G\) bounded away from zero and \((M_n+1)|h|<D\). Section 479 gives
\[
 \|f_{M_n+1,h}(s)-f_{M_n,h}(s)\|
 +\|H_h(f_{M_n,h}(X_h(s)))-f_{M_n,h}(s)\|
 \le C e^{-\nu n}(\sqrt n |s|)^4 .                              \tag{L1}
\]
For the increment, use its single monomial and the strict inner ratio in the majorant. For the defect use exact order \(M_n+1\) on a larger circle and the bounded local inverse of the current equations. Shrink \(\alpha\) as needed. On compact scaled outer segments where \(|s|\asymp n^{-1/2}\) and \(|V|\asymp n^{-3/2}\) the projection inequality is
\[
 |B_j|\le \tfrac12 |B_{j+1}|+O_{\rm e}(n),\qquad
 |d_j-d_{j+1}|\le C n^{3/2}(|B_{j+1}|+O_{\rm e}(n)).
                                                                  \tag{L2}
\]
Indeed use the exact delayed translation in (L1), then invert in the *scalar input* and \(B\). The limiting fast gain is below \(1/6\) by Horn109 (1), so \(1/2\) works. The time cost is only in the second inequality. Along such segments actual solutions written in the fixed frame have small high-chart displacements by the bounded change of basis above. The estimate \(O_{\rm e}(n)\) for the outgoing \(B\) at the negative end now follows from iterating the first inequality of (L2) over at least \(n/3\) sites. This conclusion uses no accuracy of the high chart in the center.

In particular, uniformly on common parameter disks and smaller bounded \(w\) windows,
\[
 T_{n+1,\chi}-T_{n,\chi}=O_{\rm e}(n),\qquad
 T_{n,-\chi}(w+1,h)-T_{n,\chi}(w,h)=O_{\rm e}(n).                 \tag{L3}
\]
To verify, changing either endpoint by one adds or removes one high step with defect (L1). At the incoming end this and a change of degree by at most one cost \(O_{\rm e}(n)\) in fixed coordinates after inversion. Transport through the common interval is uniformly bounded by the fixed-frame products. At the outgoing end \(B=O_{\rm e}(n)\) and (L2) applies once. One has \(O_{\rm e}(n)\) from the chart change at bounded translated \(s\) by (L1) and a polynomial conversion cost. This proves both comparisons including sign alignment at either overlap.

Define holomorphic first coefficients by the horizontal integrals
\[
 U_n(h)=\tfrac12\int_{iH}^{2+iH}T_{n,+}(w,h)e^{-i\pi w}\,dw,
 \qquad
 L_n(h)=\tfrac12\int_{-iH}^{2-iH}T_{n,+}(w,h)e^{i\pi w}\,dw .
\]
They are bounded, with possibly large constants depending on \(H\), and have exponentially small consecutive differences by (L3). By the same formula a translated length-two integral whose real starting point is in \([0,2]\) has the same value up to \(O_{\rm e}(n)\), and switching character multiplies the result by \(-1\) to that accuracy. At \(h=0\) the input time error tends to zero, the limiting fast component at the outgoing end vanishes and the outgoing reference change costs \(o(1)\), so the two limits are \(\overline{c_1}\) and \(c_1\) respectively by the critical orbit and Horn109. The convergence there is exponential by (L3).

## III. Incoming control without a growing interpolation at the two-cycle

Fix \(n=\lfloor b' y\rfloor\) with a small \(0<b'<\min(b/8,.01)\). The coefficient \(\alpha\) in Part II is henceforth small enough for all finitely many constants \(C_0=C_0(p,b',H)\) below. All exponentially small errors in \(n\) are exponentially small in \(y\). We first handle the upper **left-sector** ray. Its incoming right end is a nonzero cycle. Dividing a growing-chart error by \(V\) arbitrarily far to the right would not be permissible.

**The middle line.** The uniform connection (N5) actually holds on
\[
 Y=Q'/2+x+i t,\quad x\in\mathbb R,\quad |t|\le \delta y
\]
for some fixed \(\delta=\delta(p)>0\). On the right half the factor is \(1+e^{a(x+it)}\), on the left \(1+e^{-h(x+it)-i\pi h\sigma}\). For bounded \(|x|/y\) use compactness and the strict right half-plane margin at \(t=0\), since the nonconstant factor has modulus strictly below one except at \(x/y=0\) in the limit, where it equals \(1\). For large \(|x|/y\) use decay. Choose \(\delta\) smaller than \(p/10\). The same contractions and the agreement at \(x=0\) extend throughout this strip, and the sum of generator moduli is \(O_p(y^{-1/2})\). The holomorphic two-periodic left displacement \(D_\chi^A\) has exact zero mean and is bounded there. Shifting Fourier contours to \(t=\pm\delta y/2\) bounds each nonzero frequency \(j\) on the middle line by \(C e^{-\pi |j|\delta y/2}\). Thus
\[
                     D_\chi^A(Q'/2+x)=O_{\rm e}(y)               \tag{L4}
\]
uniformly in \(x\). This controls the *left limit*. We next recover the time on a finite right probe.

**An incoming vertical strip.** Let \(Z=Y-Q'\). Work with \(\Re Z\ge n-10,\ -\delta' y\le\Im Z\le 2W\), with fixed \(0<\delta'<p b'/10\), \(W=-\Im Q'\). Since \(p'=p+O(1/y)\),
\[
                   \Re (a Z)\le-p b'/2
\]
for large \(y\). Use the log \(-\log(-h)+\log(1-e^{aZ})\) on the right in (N3). The second factor has strictly positive real part. The contraction gives \(|s|\asymp_{p,b'} y^{-1/2}\) and
\[
 |V|\le C_{p,b'} y^{-3/2}e^{-p\,\Re Z/(2y)} .
\]
Near \(\Re Z=n+O(1)\) and up to \(\Re Z\le 2n+10\) there is also \(|V|\ge c_{p,b'}y^{-3/2}\), since \(|1+hu|\asymp |e^{a Z}|\) there. At positive heights \(\Im Z\ge H\) this branch agrees with the right frame of (N9) by continuation from infinity, where both logs tend to \(-\log(-h)\). At \(\Im Z=W/2\), corresponding to \(\Im Y=-W/2\), it agrees with the middle connection. The actual solution is constructed using the same fixed terminal displacement \(\delta(h)\) and the corrected chart. It therefore agrees on overlaps by uniqueness. Write \(D^{M},B^{M}\) for its projections to \(f_{M_n,h}\) throughout the narrower strip \(|\Re Z-n|\le 6\). These times are uniformly bounded and small. By (L2) over the next \(\lfloor n/2\rfloor\) steps,
\[
 B^{M}_\chi(Y)=O_{\rm e}(y),\qquad
 D^{M}_\chi(Y)-D^{M}_{-\chi}(Y+1)=O_{\rm e}(y).                     \tag{L5}
\]
There is no high-chart projection at the infinite cycle.

For \(Y\) on this probe with \(\Im Z=W/2\), start a translated high chart there with time \(d=D^{M}_\chi(Y)\) and zero \(B\). All sites to the left on this middle line have \(|s|\le C_p/\sqrt y\). Moreover \(|V|\ge c_{p,b'}|s|/y\). On bounded scaled \(x/y\) this follows from the nonzero factors \(1+hu=e^{a(Y+\sigma\log u)}\) and \(hu\) in \(1+1/(hu)\). At \(x/y\to-\infty\) it follows from exponential decay of \(|s|^2/|h|\). Bounded time translations incur only bounded factors. Divide (L1) by \(|V|\) and sum to the left. The sum is \(O_{\rm e}(y)\), since \(\sum |s|^3=O_p(y^{-1/2})\). The high chart lies inside the fixed normalized inverse disks along this half-track by the common fixed prefix and the lower bound on \(|V|\). At left infinity its fixed-chart time tends to the common translation \(d\), since both have identical linear coefficient. Bounded products of (N2) and the transverse estimate (L5) therefore give
\[
                D_\chi^A(Y)=D^{M}_\chi(Y)+O_{\rm e}(y).
\]
Thus \(D^M=O_{\rm e}(y)\) on the middle horizontal segment by (L4).

Finally use a width-two rectangle in the incoming strip with horizontal boundaries \(\Im Z=-\delta'y/2\) and \(W/2\). Its nearly periodic mean at the bottom differs from the exponentially small top mean by \(O_{\rm e}(y)\), by Cauchy's theorem and (L5) twice. At \(\Im Z=H\) the ordinary cotangent kernel contributes half each mean, plus nonconstant modes suppressed exponentially by the two distances of order \(y\). The side errors again satisfy (L5) twice. This proves
\[
             D_\chi^M(Q'+n+w)=O_{\rm e}(y)
                  \qquad(\Im w=H,\ 0\le\Re w\le4).             \tag{L6}
\]
The argument allows \(|\Re w|\le4\) on either side with the indicated margin. This is the incoming estimate at the upper critical return. Only exponential *absolute* accuracy is needed in (L6), so its exponent need not exceed \(Ap\).


## IV. Identification of the first spatial harmonics to exponential accuracy

All projections in this part on the long outer pieces use \(M=M_n\), much smaller than \(m\). On the **original slab only**, \(f_m\) and \(f_M\) differ by \(O_{\rm e}(y)\) in states and time, at bounded displacements, because the tail after \(M\) of the degree-\(m\) chart on its strict Section 479 circle is bounded by a geometric series, \(M\asymp y\), and time conversion costs a polynomial. This applies also to the scalar \(S\) via the bounded product of the corrected frame on the left. None of these exponents need beat \(Ap\). Retain the original \(m\) for almost-period side errors, the bottom bound of \(S\), and the stationary transverse error, where the rate does need to beat \(Ap\).

**Upper characteristic of the left-sector jump.** At the edge \(Z=Y-Q'\), \(\Im Z=H\), choose an even integer \(J\) so \(w=Z+J\) has \(0\le\Re w<2\). Use a single choice on a whole horizontal interval of length two, so \(0\le\Re w\le4\). The actual solution at \(Q'+w+n\) is exponentially close to zero high data in normalized units by (L5)–(L6). On the central block propagate by the Part II products. At \(Q'+w-n\) its high time is \(T_{n,\chi}(w,h)+O_{\rm e}(y)\), and its high fast component is \(O_{\rm e}(y)\), since the input character at \(w\) is \(\chi\). From there to the original probe one has \(-1.7y\le\Re Z\le -n+4\) on this edge. Throughout this interval \(|s|\asymp_{b',p}y^{-1/2}\), \(|V|\asymp_{b',p} y^{-3/2}\), by the scaled quotient and \(1+hu\), so (L2) gives the same high time up to \(O_{\rm e}(y)\). Switch charts at the probe. It follows that the first line of (N9) holds with \(T_{n,\chi}(w,h)+O_{\rm e}(y)\) in place of its critical approximation.

**Lower characteristic of the left-sector jump.** At \(\Im Y=-H\) choose \(w=Y-J\) with \(J\) even as above. The short probe defining \(S\) starts with zero high data. Switch to \(M\) there and use the outer segment from \(Y\) to \(w+n\). For \(n\le\Re Y\le4.8y\) the exponential quotient stays strictly away from its first return and \(e^{hY}\) is bounded away from zero. Thus the identical bounds on \(|s|,|V|\) and (L2) give exponentially small incoming time and fast data. At the central output \(w-n\) the time is \(T_{n,\chi}(w,h)+O_{\rm e}(y)\) and the fast error is \(O_{\rm e}(y)\). From this site to left infinity \(\Re(hY)\ge p b'/2\) at large \(y\). The \(U\) formula gives \(|s|\le C_{p,b'} y^{-1/2}e^{p\Re Y/(2y)}\) and \(|V|\gtrsim_{p,b'}|s|/y\). Propagate the high chart with the central output time held fixed. The same (L1) summation as before shows that the left limit is that time within \(O_{\rm e}(y)\). This gives the second line of (N9) with the lower \(T_{n,\chi}\) and exponentially small error.

**Positive-sector jump.** On the upper edge of Passage109 use \(Z=Y-2\pi i/h\) and \(w=Z+J\) with \(J\) even. The character at \(w\) is now \(-\chi\). For \(\Re Z\ge n\), \(\Im Z=-H\), \(\Re h>0\), the \(U\) frame gives
\[
 |s|\le C_{p,b'}y^{-1/2}e^{-p\Re Z/(2y)},\qquad |V|\gtrsim_{p,b'}|s|/y .
\]
Indeed \(\Re(hZ)\ge p b'/2\) and \(1+hu=e^{hZ}U^{h\sigma/(1+h\sigma)}\). The fixed terminal time at right infinity is zero because the exact germ and the fixed chart share their linear coefficient. Summing (L1) from infinity gives exponentially small incoming time and fast data at \(w+n\). For \(-1.7y\le\Re Z\le-n+4\), the scaled quotient and generator have the same compact bounds as above. Propagate the central output to the probe by (L2) and switch to \(m\). Thus the upper edge in Passage109 has time \(T_{n,-\chi}(w,h)+O_{\rm e}(y)\). The larger \(H\) used here is allowed by restricting its strip, retaining the lower edge and the same side error estimate. These verifications cover all unbounded segments without a near-cycle inverse at infinite distance.

**Projection back to the fold.** In the cotangent formulas extract the first harmonics of these bounded central functions. The translations of \(w\) by even integers leave the exponential factors unchanged. By (L3), integration on the moving horizontal interval uses \(U_n(h)\) or \(L_n(h)\) to accuracy \(O_{\rm e}(y)\), with the sign of the character. On the left-sector middle line this gives
\[
 \begin{aligned}
 D_\chi(Y)&=\mu_\chi+\chi U_n(h)e^{i\pi(Y-Q')}+v\,O_{\rm e}(y),\\
 S_\chi(Y)&=\chi L_n(h)e^{-i\pi Y}+v\,O_{\rm e}(y).
 \end{aligned}
\]
The higher modes are \(O_p(v^2)\) there by bounded edge data and separation. Since \(v=e^{-\pi W/2}\) is itself exponentially small this is admissible. The means of \(S\) and the side errors are smaller even than \(v^2 O_{\rm e}(y)\) by the original \(m\)-based estimates. These estimates hold on fixed-width neighborhoods of the middle line, hence also under a fixed number of \(Y\)-derivatives. Repeating (N12) yields
\[
 \mu_\chi=E\{i\pi L_n(h)U_n(h)+O_{\rm e}(y)\}.
\]
At bounded observation heights the first lower-edge projection gives
\[
 D_\chi(Y)= E\{\chi U_n(h)e^{i\pi Y}
                 +i\pi L_n(h)U_n(h)+O_{\rm e}(y)\}.
\]
Higher modes here are \(O_p(|E|^2)\), while the upper nonconstant modes are \(O_p(e^{-\pi y})\). The phase in the second half of this argument is a *product* of two holomorphic functions of \(h\). Replacing this product by a modulus squared away from zero would destroy holomorphy. The right-sector positive jump uses \(-\chi L_n(h)e^{-i\pi Y} e^{-A/h}\) with relative uncertainty \(O_{\rm e}(y)\) by its single-sided kernel.

Let \(a_*=A\) for the right-sector positive ray and \(a_*=-A\) for the left-sector negative ray. Write \(F_{\rm side}\) for the corresponding solution. With \(h=z/y\), \(z=\pm p+i\sqrt{1-p^2}\) in the corresponding case, one obtains
\[
 \frac{e^{a_*/h}}{h}(F_{\rm side}(h)-P_m(h))
           =C_{a_*,n}(h)+O_{\rm e}(y),
 \qquad n=\lfloor b'y\rfloor,
\]
where
\[
 \begin{aligned}
 C_{A,n}(h)&=-\tfrac12 L_n(h)e^{-i\pi\Omega_n(h)},\\
 C_{-A,n}(h)&=\tfrac12 e^{A\sigma(h)}U_n(h)
                   \{e^{i\pi\Omega_n(h)}+i\pi L_n(h)\}.
 \end{aligned}                                                     \tag{L7}
\]
Here \(\Omega_n\) is the *original short position at degree \(n\)*, distinct from the central map. Indeed the exact shifted residual gives the sectorial position equal to \(\Omega_m\) up to \(O_{\rm e}(y)\) by the jump itself, and \(\Omega_m-\Omega_n=2(P_n-P_m)/h=O_{\rm e}(y)\) by the uniform increment bounds along \(|h|\le c/m\). Thus each replacement in the phase produces only a relative exponentially small error. The integer \(N\) still comes from \(m\), and its phase cancels the sign exactly before replacement. At annulus endpoints either one-sided choice suffices. The initial short chart estimates give bounded holomorphy of \(\Omega_n\) and exponential differences on common disks (for division by \(h\) use the vanishing at zero and the maximum principle on the disk boundary). The two sequences in (L7) are therefore bounded holomorphic on \(|h|\le b/n\), after choosing \(b\) small from the outset, with differences \(O_{\rm e}(n)\) on the common smaller disk. The zeroth coefficients tend to the constants of Passage109 and (N14). This proves the approximation condition of Beyond110.

**Choice of constants and uniformity.** First fix \(p,c\) as in Part I with \(Ap<.01\). Choose the clearance \(H\) large enough for all fixed-frame products and the critical comparison. Choose \(b\) small for the central mesh disk and the short-position disk, \(0<b'<\min(b/8,.01)\), then the two strip widths in Part III. The finitely many outer bounds on \(\sqrt n |s|\), including their bounded translations, now have a common finite maximum \(C_0\). Choose \(\alpha\) last so that (L1) has a strict inner ratio simultaneously for all of them. The exponent in (L1) may be much smaller than \(Ap\). Each such error comes with a full exponential from kernel projection or a pair of half exponentials in the mean, as above. All absolute errors requiring an exponent larger than \(Ap\) use the original degree \(m\) and its fixed-margin estimates. The choice \(n=\lfloor b'y\rfloor\) is independent of the annulus and both one-sided choices of \(m\) are covered. No assertion is uniform as \(p\) approaches zero.


## V. From the disk approximations to the slit germs

One can skip the intermediate Gevrey estimates in Beyond110. Multiply each \(C_{a_*,n}\) by the analytic multiplier \(A_b(t,h)\) of Jump109 with \(b=h\) or \(\epsilon\) in its notation. In this part write \(b_0\) for the mesh disk constant called \(b\) above. In the inverse radial parameter \(v=1/y\) put
\[
 G_n(v,t)=C_{a_*,n}(z v) A_b(t,zv).
\]
On a fixed complex disk of \(t\) about \(a_*\), write \(G_n=\sum_{j\le n} g_j\) by consecutive differences from a fixed large initial index. The initial term is included. Then
\[
       \sup_{|v|\le b_0/j}|g_j(v,t)|\le C e^{-\nu j}
\]
for some constants \(C,\nu>0\), where \(g_j=G_j-G_{j-1}\) after the initial term. For the Taylor coefficients \(g_{j,l}(t)=[v^l]g_j(v,t)\), define the entire functions
\[
 b_j(u,t)=\sum_{l\ge1}g_{j,l}(t)\frac{u^{l-1}}{(l-1)!},
 \qquad |b_j(u,t)|\le C e^{-\nu j}\frac{j}{b_0}e^{j|u|/b_0}.
\]
Choose \(\eta>0\) with \(2\eta/b_0<\nu/2\). Then \(B(u,t)=\sum b_j(u,t)\) is jointly holomorphic for \(|u|<2\eta\) and \(g_0(t)=\sum g_{j,0}(t)\) converges normally. For \(j\le n\le b'y,\ b'<b_0/8\), termwise exact Laplace integration gives
\[
 g_j(1/y,t)=g_{j,0}(t)+\int_0^\infty e^{-uy} b_j(u,t)\,du .
\]
The tail after \(\eta\) costs at most \(C e^{-\nu j}(j/b_0)e^{-7\eta y/8}/(7y/8)\). On \([0,\eta]\) the omitted indices \(j>n\) and their constants cost \(O_{\rm e}(y)\). Consequently the **actual** normalized integrand amplitude equals
\[
                 g_0(t)+\int_0^\eta e^{-uy}B(u,t)\,du+O_{\rm e}(y),           \tag{L8}
\]
uniformly and holomorphically in \(t\) near \(a_*\). Discontinuities of the error in \(y\) at the interfaces are harmless.

Substitute (L8) in the upper radial integral. Write \(\omega_*=(a_*-t)/z\), \(Y_0\) for the fixed lower integration limit, and initially take \(\Re\omega_*>0\). The error defines an analytic germ about the endpoint by the extra exponential decay. Fubini for the other terms gives the sum
\[
 g_0(t) E_1(Y_0\omega_*)+
 \int_0^\eta B(u,t) E_1(Y_0(u+\omega_*))\,du,\qquad
 E_1(s)=\int_1^\infty e^{-sr}\frac{dr}{r}.
\]
Since \((E_1(s)+\log s)'=(1-e^{-s})/s\) is entire, it suffices to handle \(\int B(u,t)\log(u+\omega_*)\,du\). Take the holomorphic primitive \(P(u,t)=\int_{-\omega_*}^u B(v,t)\,dv\) on \(|u|<2\eta\). Then
\[
 \int_0^\eta B(u,t)\log(u+\omega_*)\,du
   = P(\eta,t)\log(\eta+\omega_*)-P(0,t)\log\omega_*
               -\int_0^\eta\frac{P(u,t)}{u+\omega_*}\,du .
\]
The quotient extends jointly across its apparent pole, and \(P(0,t)=O(\omega_*)\). Therefore the singular germ is analytic plus analytic times \(\log\omega_*\). The same applies independently on the reflected ray. Comparing on the radial interval fixes the branch constant when replacing \(\log\omega_*\) by \(\log(1-t/a_*)\). Both nonradial arc terms are holomorphic near this endpoint by their strict margin. Thus each endpoint has a locally slit continuation
\[
  B_\epsilon(t)=J_\pm(t)+\Lambda_\pm(t)\log(1-t/(\pm A)),
     \qquad J_\pm,\Lambda_\pm\ \text{holomorphic},\quad
                 \Lambda_\pm(\pm A)=\lambda_\pm .                  \tag{L9}
\]
The sign convention here has \(\lambda_+=-K<0\) and \(\lambda_->0\). For the pure \(h\) transform delete the respective factors \(e^{\pm A/2}\) from the two leading coefficients. The argument obtains the local result before using any assertion concerning the rest of the circle.

## VI. Pointwise coefficients, conditional only on the disk and the two passages above

Assume the directional continuation of Theorem 129. Put \(f(x)=B_\epsilon(Ax)\). Every point of \(|x|=1\) away from \(\pm1\) has a neighborhood in its rectangle. The two local germs (L9) agree with the interior function by the radial identity and the connected overlap in sufficiently small disks. These disks and compactness of the remaining arcs give a disk of radius \(1+\delta\) with outward radial slits at \(\pm1\), after decreasing \(\delta>0\). Indeed the overlaps of each small disk with the open rectangle are convex and lie off the slits.

Subtract the degree-one Taylor polynomial of each logarithmic multiplier in \(1\mp x\), times the corresponding logarithm. At either endpoint the other subtraction is holomorphic. Subtract also a cubic Hermite polynomial matching the remaining analytic parts through first order at both endpoints. The resulting function is bounded by \(C|1\mp x|^2(1+|\log(1\mp x)|)\) there. Indent at both ends by radius \(1/k\) and use oblique rays \(\arg(1\mp x)=\pm\phi,\ \pi/2<\phi<\pi\), as in Average110. On those rays \(|x|\ge 1+|1\mp x||\cos\phi|\). This gives coefficient error \(O(k^{-3}\log k)\). The linear-log terms have coefficients \(O(k^{-2})\) by direct differencing of \(-1/k\). Hence
\[
 \boxed{\displaystyle B_{k+1}
    =\frac{(k-1)!}{A^k}\left(K-(-1)^k\lambda_-+O(k^{-1})\right).}
\]
The same subtraction to any fixed order gives a complete inverse-order expansion, with separate even and odd scales. In particular the proposed physical conclusion is \(B_{2j}>0\), \(B_{2j+1}<0\) for all sufficiently large \(j\). No effective threshold follows. The conclusion is much stronger than the radial and average assertions and warrants a separate review, especially (L4)–(L6), the exponential comparisons in (L7), and the inherited common-domain proof in Theorem 129.

