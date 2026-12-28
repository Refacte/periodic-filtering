# Theorem 150 and the physical scale on a complex mesh disk

[Statement and proof](../paper/Energy116.tex) · [Original gauge computation](../computations/gauge116.py) · [Original derivation](GaugeReview116.md) · [Alternate calculation](../computations/gauge117.py) · [Transcript](../computations/gauge117.log)

The theorem survived this audit under its stated physical identifications. The direct calculation below goes through degree 1001 without the substitution by the critical coordinate, Lagrange inversion or numerical DFTs. It uses the equations in [cycle104](../computations/cycle104.py), the FLINT interval library and the endpoint intervals already in the package. The all-orders conclusion and the complex disk estimate also use the Wiener proof. No stationary time coefficient of order 228 is asserted here.

## 1. Statement, signs and domains

**Energy116 lines 5–11.** The index conversion starts with \(k=n-1\), then \(m=k-1=n-2\), then \(a=m-2=n-4\). In particular \(s_{229}=1\) and \(s_{230}=228/226\). The scalar \(b=L-K\) in the projection is distinct from the function \(b(h)=\beta(-\epsilon)\) in Section 420. At \(Z=-\epsilon\), \(h=-\log(1+Z)\) and \(h/\epsilon=\log(1+Z)/Z\) has constant one. Thus \(x_n=(-1)^nB_n\) has analytic summand \(q_n\), plus the formal coefficient of \(+\tfrac12\log(1+Z)\Omega_*(-\log(1+Z))\). This coefficient identity at the stationary fold does not require convergence of the series for \(\Omega_*\).

The numerical root guard in signs104.py line 54 places the true \(R_0\) within \(10^{-60}\) of \(0.202895118378028313227956117889631423226642102991373220785019\). Hence \(R_g<R_0\). This tiny strict gap matters in a bound for all orders. The direct calculation separately brackets the same critical point and checks the inequality with \(R_g\).

**Lines 13–29.** The sign and monotonicity claims concern \(q_n\) only. At every retained degree the stated identity is exact since \(c_n^*=U_n^*-w_nG_n\). Both \(V\) and \(\Gamma\) are added to the stationary residual \(S\). Multiplication of \(w_n=A^{n-1}/(n-2)!\) by \(s_n\) cancels two factors, leaving \(A^{n-1}/(D\,a!)\), \(D=226\cdot227\). The norms on the derivative row use \(a^2\) in the sum of squares. No angular \(2\pi\) is needed under normalized Haar measure and the ordinary power-series derivative.

**Lines 31–40.** At 229 the sign of \(x_{229}\) may be zero. At 230 positivity is strict. Thus the respective tests are
\[
 S_{225}\le -V_{225}-s_{229}U_{229}^*/b,\qquad
 S_{226}> -V_{226}-s_{230}U_{230}^*/b .
\]
Using the printed interval coefficients in [multi115.log](../computations/multi115.log) and the \(b\) interval in [endpoint111.log](../computations/endpoint111.log), the new calculation encloses the boundaries in
\[
 -174.0755241\ \pm 6.94\cdot10^{-8},\qquad
 -93.8875637\ \pm 7.60\cdot10^{-8}.
\]
In particular \(225|S_{225}|>39166\) is necessary at onset. The weaker rounded raw-coefficient inequalities in lines 34–35 follow strictly even in the first equality case, by strict bounds on \(V\). The bound on \(\|S\|\) in lines 39–40 uses both triangle inequalities with \(\|H\|<10.22\), an independent and stronger hypothesis. None of these boundary calculations determines the physical value of \(S_{225}\).

## 2. The Wiener computation and identification

**Energy116 lines 46–52 and gauge116.py lines 5–23.** With \(u=\eta t^2\), \(\eta=(201/200)^2\), the variable of the original chart is \(Z=R_0u(2-u)\). The unknown rate is the inverse branch with \(\alpha(0)=\alpha_c\). Its value at \(u=1\) is forced to be the critical rate \(\alpha_*\). The cycle multiplier \(M\) is for the double forward step. It is the root with \(M(0)=1\). The other root, with constant \(e^{8\alpha_c}\), would not permit the logarithmic division. Reversal would change its sign. The rate, nonconstant cycle and multiplier are the three fixed points from [Signs104](Signs104.md). The following details are important to using them here.

* In signs104.py lines 41–62 and 192–205 the critical roots are enclosed by sign brackets after Newton proposals. Writing \(\alpha=\alpha_c+(\alpha_*-\alpha_c)u+u(u-1)v\), the divided characteristic equation uses a zero at \(u=0\) and a double zero at \(u=1\). The latter follows because the rate derivative there and the derivative of \(u(2-u)\) both vanish. Back division by \(u-1\) has norm at most \(1/(\eta-1)\) on the even space. Division in the trial step can simply define a proposal. The exact zeros are needed for the residual and its linearization.
* In lines 206–225 the even residual vanishes at zero. The odd residual also has vanishing linear term by the critical pencil. The variations in width and center parameters have the prescribed odd and even parity. This gives the displayed divided residuals and divided Jacobian, including the plus sign in the reflected width derivative. The positive first width coefficient excludes the constant cycle. The code uses the inverse enclosure as a bound for a single inverse fixed at the proposed center, independently of the varying second factor in the products. Those products enclose the fixed inverse times every admissible derivative.
* In lines 226–242 the unknown is \(y=\log M/u\), with the removed \(u\) justified by the exact constant of the characteristic equation. The returned value \(-(\log(1+Z)/u)/y\) is precisely \(\beta\). Germ identification uses the earlier cycle result, including \(M_Z(0)=-2\).
* Products charge the full discarded polynomial tail. Inversion uses a Neumann residual. The exponential residual is integrated along \(v t\), \(0\le v\le1\). The norm of \(p(t)-p(vt)\) is bounded by the nonconstant coefficient norm because the coefficient factor is \(1-v^j\). This explains the one exponential factor in signs104.py line 144. Truncated trial polynomials alone would give no analytic error estimate.

**Gauge116.py lines 25–58.** At spatial degree \(n\), \(p,q,U,V\) give the linearized rows at \(x=\zeta^n\), \(\zeta=-\exp(\log(1+Z)/2)\). The first row contains \(x-1\) on the center and on the interior product. The second uses \((1-rx)J_n-4F_n\), where \(r=e^{-4\alpha}\). The interior convolution is \(C_i F_{n-i}\) in the second row, different from the width-center product of the first. Differentiating the exponentials supplies \(i/n\), and the omitted \(i=n\) terms are precisely the linearized unknowns. Cramer's rule gives the center numerator \(Ud-ph_*\) with the two known residuals on the left. The code restores both linear terms at degree two before forming the cubic. For the quadratic determinant \(\Delta\), the identity \(\Delta(\zeta)=0\) holds by the rate equation. Since \(\zeta^3-\zeta=-\epsilon\zeta\),
\[
 \Delta(\zeta^3)/\epsilon=-\zeta(d_1+d_2(\zeta+\zeta^3)).
\]
This recovers \(T=\epsilon C_3\), agreeing with the physical \(t_3=C_3\) in Section 420. The alternate solve below removes the zero directly.

**Gauge116.py lines 59–76.** Let \(v=p+e\), \(\|e\|\le E\), \(\|v^{-1}\|\le F\). The guard \(FE<.01\) bounds the norm of \(\log(1-v^{-1}e)\) by \(2FE\) and the inverse norm of \(p\) by \(2F\). The derivative residual for a point proposal \(P\) is \(p'-pP'\). Its integral after division by \(p\) costs at most \(2F\|p'-pP'\|\). The constant branch is fixed by \(p(0)>E\). Only polynomial representatives are differentiated. The exact zero of \(\log(1+Z)\) in \(u\) justifies the cut in \(h_e=\log(1+Z)/Z\). From \(\ell_*^2=\beta/(h_e T)\) one gets
\[
 Q=\tfrac12\log(2\beta)-\tfrac12\log T+(\beta-\tfrac12)\log h_e.
\]
The actual gauge is \(Q-Q(0)\) and \(Q(0)\ne0\). Positive orders are unchanged. The printed error \(1.70978910\cdot10^{-23}\) with its reported rounding radius proves the manuscript's \(1.71\cdot10^{-23}\) bound. The raw code guard by itself allows \(2\cdot10^{-23}\).

## 3. Infinite signs and the numerical tables

**Energy116 lines 54–64 and gauge116.py lines 78–117.** Put \(X=Z/R_0\). From \(u=X/(2-u)\), for \(1\le j\le n\) one has
\[
 [X^n]u^j=\frac jn 2^{j-2n}\binom{2n-j-1}{n-j}.
\]
The \(j=1\) value is \(c_n\). Dividing by \(j c_n\) gives the printed weights and their ratio. For fixed \(j\) each factor increases weakly to one, with the zero extension below \(n=j\). For \(3\le j\le n\) subtraction of the binomial formula gives
\[
 (2n-5)(2n-3)(W_{n,j}-W_{n-1,j})=(j-1)(j-2)W_{n-2,j-2}.
\]
For the edge \(j=n\) the second weight is zero. The two initial weights at \(j=1,2\) have zero difference when \(n\ge3\). This proves the difference identity including the edge. In gauge116.py line 99 the new index is \(i=j-2\). The \(j=2\) term vanishes.

For \(k=1,3\), the coefficient error in the falling moment is at most \(k! E/(\eta-1)^k\) by the binomial theorem. The code's extra factor \(\eta^k\) is conservative. It includes errors in retained coefficients and all omitted degrees. The lower bound for the third moment row uses the positive parts with weights at 999 and negative parts with unit weights, then subtracts that error. This is valid for all \(n\ge1001\). The finite comparisons start at \(n=5\) for strict monotonicity of the positive normalization. The ratio of successive \(n^{3/2}c_n\) is \((2n-3)\sqrt n/(2(n-1)^{3/2})\), which gives the stated squared loss exactly. In the infinite range the gain \(1.5/n^2\) exceeds the loss \(.548/n^2\). Absolute moment summability justifies passing to \(Q'(1)\). Stirling gives the limit.

**Energy116 lines 66–67 and gauge116.py lines 118–188.** The finite sum ends at \(a=316\). At \(n=321\) the positive terms are bounded by replacing both radii by \(R_g\) and their combined amplitude by \(.204\), since \(.155+.0485<.204\). The derivative-weighted ratio is bounded by \(A/(R_g(n-4))<1/3\). Hence twice the first squared bound covers the square tail, and \(3/2\) times the first bound covers the absolute sample tail. The coefficient vector uses positive-angle evaluation by multiplying the inverse DFT by 2048. The forward DFT in the original checks the first grid. The new calculation checks both serialized grids directly. The original norm assertions allow a little more than some printed table intervals. The new verifier checks the exact endpoints printed in the paper.

## 4. Independent direct jet and sample check

Run python -B gauge117.py from the [computations directory](../computations/README.md). The first part uses \(X=Z/R_0=t^2\), with no critical-coordinate pullback. Here \(t\) denotes a new formal variable. In [gauge117.py](../computations/gauge117.py), lines 19–41 revert the exact equilibrium rate series after removing its known zero. Set \(w=tA(t^2)\), \(d=\tanh\alpha_c+t^2 D(t^2)\), \(p=1+w\). Write \(g=\cosh(\alpha p)\), \(b_1=\sinh(\alpha p)/p\) and
\[
 F_j=e^{-\alpha d/p}\bigl(g+(d/p+j)b_1\bigr),\qquad
 H=F_{-2}(w,d)-rF_2(-w,d).
\]
For \(w=tA_0\) and \(d=\tanh\alpha_c+t^2D_0\), the two leading equations are \(H_2=0\) and \(H_3/A_0=0\). They are affine in \(A_0^2,D_0\) by parity and the critical vanishing linear coefficient. Evaluation at \((A_0,D_0)=(1,0),(1,1),(2,0)\) recovers the two rows. We take the strictly positive \(A_0\).

Lines 42–77 perform exact formal Newton doubling. For \(Y=H_w,\ J=H_d\) the divided residual and Jacobian are
\[
 (H_e/t^2,H_o/t^3),\qquad
 \begin{pmatrix}Y_o/t&J_e\\Y_e/t^2&J_o/t\end{pmatrix}.
\]
The equality \(Y(0)=0\) follows from the critical pencil. The divided functions are formal series in \(t^2\) for arbitrary perturbations of \(A,D\). The determinant has nonzero constant. If the current polynomial solves the equations modulo \(t^{2m}\), the correction begins at \(t^{2m}\) and the Taylor remainder is divisible by \(t^{4m}\). Thus one step suffices through fewer than \(2m\) powers of \(X\), with the lower coefficients retained. This is exact degree arithmetic using inclusions. No convergence assumption on a numerical Newton iteration or on the infinite chart enters. For a target of \(n\) coefficients in \(X\), working modulo \(t^{2n+2}\) leaves all even powers through \(2n-2\) after division by \(t^3\). The drop operations are justified by the exact identities just proved. Numerical overlap with zero is only a consistency check.

Lines 78–90 form the two-step characteristic root via the physical matrices in cycle104.py. Terms through \(t^{2N+2}\) of the even multiplier require \(w\) through \(2N+1\) and \(d\) through \(2N+2\), both present after lifting \(N+1\) coefficients. The zero constant of \(\log M\) and parity justify dropping two powers. In lines 92–132 the degree-two and degree-three exponential known parts are evaluated directly using \(L_1^2/2\) and \(L_1L_2+L_1^3/6\) in each exponent after removing its constant factor. This avoids the previous spatial recurrence. Now
\[
 T=-R_0\frac{Ud-ph_*}{\Delta(\zeta^3)/X}.
\]
The determinant has vanishing constant exactly at \(\zeta(0)^3=-1\). We divide by \(X\) by dropping this constant, with an extra coefficient of \(\alpha\) retained, and check the resulting positive \(T(0)\). This route computes \(\ell_*\) directly and takes the logarithm of its normalized ratio before adding \(\beta\log h_e\).

The run through \(N=1001\) gives interval radii below \(10^{-70}\) for all \(R_0^n q_n\). The finite sign tests and the squared normalized comparison are strict. In particular
\[
 229^{3/2}R_0^{229}q_{229}=0.1506086464493390488047832\ \pm 2.41\cdot10^{-26}.
\]
Lines 134–183 check all four norm intervals, using \(b=4503063780.4878928094\pm6\cdot10^{-11}\) from endpoint111.log. Complex Horner evaluation at positive angles, followed by rectangular inflation for the analytic tail, lies inside every stored rectangle on both grids, 4096 in total. The independent finite calculation still shares the interval arithmetic library, cycle equations and analytic estimate for the infinite tail.

## 5. Disk estimates for the physical parameters

Use \(\|v\|_\delta=\sum_j|[\epsilon^j]v|\delta^j\) for the absolute coefficient norm at \(\delta=10^{-3}\). In particular this norm controls the entire closed complex disk. The last block of the new script returns to the original Wiener enclosures. The analytic inverse \(u(Z)=1-\sqrt{1-Z/R_0}\) has positive Taylor coefficients at positive orders. With \(Z=-\epsilon\),
\[
 \|u\|_\delta=1-\sqrt{1-\delta/R_0}<.002467372.
\]
For any even representative \(P\) with norm error \(E\) in the original variable \(t\), \(u=\eta t^2\), removing the **true** constant costs at most
\[
 \|v-v(0)\|_\delta\le
 \sum_{j\ge1} |P_{2j}|(\|u\|_\delta/\eta)^j+E .
\]
Projecting out the constant is contractive. This needs no second debit for the uncertainty of the polynomial constant. Applying the estimate to the rate, log multiplier quotient, cubic and divided logarithm gives
\[
 \|\alpha-\alpha_c\|_\delta<.001230,\quad
 \|\beta-\tfrac12\|_\delta<.000943,\quad
 \|T-T(0)\|_\delta<.000326,\quad
 \|h_e-1\|_\delta<.000502.
\]
Let \(b',c',d'\) be the computed upper bounds for the last three quantities before decimal rounding. Then \(T_0=T(0)\in(.20524846,.20524847)\), \(\ell_0=(2T_0)^{-1/2}\). All square roots and inverses are on their analytic branches by the absolutely convergent binomial expansions. The majorant of \(\sqrt{1+x}\) at an absolute norm \(v<1\) is \(2-\sqrt{1-v}\). Thus
\[
 F=\frac{2-\sqrt{1-2b'}}{\sqrt{(1-c'/T_0)(1-d')}},\quad
 \|\ell_*\|_\delta\le\ell_0 F<1.564,\quad
 \|\ell_*-\ell_0\|_\delta\le\ell_0(F-1)<.0032.
\]
Finally \(h=\epsilon h_e\) and \(2\beta-1\) vanishes at the origin. Division by \(\epsilon\) costs exactly \(1/\delta\) for this zero-constant series, so
\[
 \|\sigma\|_\delta\le 2b'/(\delta(1-d'))<1.887,\qquad \sigma=(2\beta-1)/h.
\]
The script prints the analogous bounds at radii .002, .01 and .05. These estimates apply to the analytic parameter functions. The remaining formal stationary time is a separate unknown.
