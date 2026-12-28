# Derivative margins, contours and the remote tail

[Source under review](../paper/Energy116.tex) · [Independent verifier](../computations/tail117.py) · [Transcript](../computations/tail117.log) · [Theorem 148 and its corrected hypothesis](../paper/FurtherReviewed116.tex)

Theorems 151, 152, 157 and 158 survive this audit, subject to the earlier analytic identifications. Sections 1–4 check their arguments, including the index shifts and strictness conventions. Sections 5–8 give stronger alternatives to the derivative estimate. They still require physical information. In particular none encloses an unknown stationary coefficient.

Run python -B tail117.py in the [computations directory](../computations/README.md) with python-flint and assertions enabled. The checker imports no earlier verifier and uses the inflated balls printed in [multi115](../computations/multi115.log) and the leading constants in [endpoint111](../computations/endpoint111.log). The FLINT backend and analytic inputs are shared. These are separate checks of the passage from the endpoint data to the comparison statements. They do not independently validate the analytic construction producing those data.

Use \(D=227\cdot226,\ a=n-4,\ m=a+2,\ k=a+3,\ A=2\pi^2,\ b=L-K\). In this note abbreviate
\[
 s(a)=\frac{(a+1)(a+2)}D,\qquad U(a)=U_{a+4}^*/b,\qquad
 v(a)=U(a)-C g_{a+4},\qquad m_a=s(a)|v(a)|.
\]
Use \(C=.0485\) except when varying it explicitly. Put \(u_0(a)=1\) on odd \(a\), \(1+2K/b\) on even \(a\). The 11-term sum is \(U(a)=u_0(a)+\sum_{j=1}^{10}c_j/(a+2)_j\) with positive parity-specific \(c_j\) including the factor \(A^j/(\pi b)\). The notation \((x)_j\) denotes a falling factorial. The quantity \(T_a=a m_a\) is a derivative margin.

## 1. Theorem 151, lines 72–97

**Lines 72–78 and 88.** For a changed amplitude the coefficient being measured is \(h_a=s(a)(w_n x_n/b-v(a))\), so its derivative has coefficient \(ah_a\) at degree \(a-1\). Since \(v(225)<0\) throughout this amplitude interval, \(x_{229}\le0\) corresponds to \(225h_{225}\le T_{225}\), allowing equality. From 226 onward \(v(a)>0\), and \(x_n>0\) requires \(ah_a>-T_a\). A single nonzero derivative coordinate of magnitude arbitrarily close to the least margin from above defeats any larger open radius. In the closed case equality works if only 225 minimizes. At a tie involving 226, zero at 230 is fatal. These witnesses prescribe comparison errors, with no assertion of physical realizability. The first two factors are exactly 225 and 228.

**Lines 79–84 and 90–95.** The ratio of consecutive \(m Cg_{m+2}\) is \(A/(R_gm)\) times \(((m+2)/(m+3))^{3/2}\). Its upper bound is below one half from \(m=238\), and the initial quantity is below one there. Replacing its numerator by \(d\) subtracts \(d/m\) from the normalized lower bound. Multiplication by \((m)_3\) gives a cubic with positive second derivative on the interval in use, a quadratic with positive coefficient \(\alpha_1-d\) at the two stated values of \(d\), a linear term, a constant and positive reciprocal products with positive second derivatives. Thus the common minorant has increasing differences. Values at 307 and 309 above the actual upper bound at 308 force both exterior sequences to increase outwards. The original direct tests cover \(n=232,\ldots,239\), then \(m=238,\ldots,267\), without a missing index at \(n=240\).

The new check replaces that convexity argument by direct comparisons through \(a=999\) using the printed balls, then \(T_a>a^3/D\). It also verifies the first three margins and the entire ordering by evaluating both amplitude endpoints for the two affine constraints, using monotonicity of the remaining positive margins. The active lines meet at
\[
 C_*=\frac{225U(225)+228U(226)}{225g_{229}+228g_{230}}.
\]
One rises and the other falls. The verifier checks both margins at the enclosed intersection and at the proposed fixed decimal. The maximum pertains to the stated amplitude interval.

**Line 97.** The synthetic bound of 1954 requires no grid to certify its own sign test. Moving the amplitude changes the vector whose norm is constrained. The physical test cannot reuse a norm at the old amplitude without a transport estimate.

## 2. Theorem 152, lines 102–127

**Lines 102–108.** On the circle \(W\) is imaginary, hence \(\Re(30W-W^4)\le0\). The positive radial limit at the join has \(W\to+\infty\), so both traces tend to zero. At \(z=0\), \(W=1\) and the coefficient of \(z^{227}\) is \(e^{29}\). Taking \(W=t e^{i\pi/4}\) gives a positive fourth-power term on an interior approach. This specifically attacks the former trace-only reading. With the revised one-sided boundedness the connectors cost a vanishing arc length times a bounded integrand.

**Lines 110–121.** The outer integration is bounded by normalized angular Cauchy–Schwarz. Subtracting any degree-226 polynomial leaves every retained coefficient unchanged. On the pair of cuts the factor \(2\pi\) and the sum of the two absolute jumps are already included in \(Q\). The normalized jump contribution is bounded by \((227)_{11}J/(m)_{11}\) using the decreasing tilt and the nondecreasing envelope. Each parity can be compared separately after multiplying by \((m)_{11}\). The product with every positive reciprocal term increases and the geometric subtraction decreases. Both starts after 227 exceed \(M(227)_{11}\). This bound on the jump cost and the separate outer comparison justify the use of a *sum* of budgets.

**Lines 123–127.** The common lower bound for positive \(v\) is a positive linear combination of reciprocal products and a constant after combining the loss with the first numerator. Each summand is log-convex. Multiplication by the positive geometric factor preserves log-convexity. If the values at 461 and 463 exceed the threshold and the intermediate one falls below it, monotone ratios exclude any other failing integer in the domain of this minorant. The independent check instead tests all degrees 226 through 999 except \(a=460\) at the lower radius, then uses \(v(a)>1\) and \(\rho^{775}>M/b\). At \(a=460,\ m=462,\ n=464\), the difference \(462-227=235\) gives the critical exponent in the radius formula. The polynomial witness produces a zero at 464 and has the advertised quotient norm by Fourier orthogonality. At the critical radius it excludes the closed test. Strictly above, only a zero at 229 can occur on the budget boundary. The proof is sharp for the stated unrestricted comparison implication.

## 3. Theorem 157, lines 221–244

**Lines 221–230.** The DFT equality is used only at retained residues. A low polynomial of degree at most 224 does not enter those rows. Even the weaker tail-only hypothesis bounds all higher modes capable of interfering with these rows. Indeed for \(225\le j<N\),
\[
 r^{-j}d_j(H)=h_j+\sum_{\ell\ge1}q^\ell h_{j+\ell N},\qquad q=r^N .
\]
The derivative projected *after selecting the coefficients* contains frequency \(N-1\) from degree \(N\). Interchanging differentiation and projection would omit the first hidden mode. The first bin needs an upper bound on \(h_j\), all others need a lower bound.

**Lines 232–239.** Dividing by \(r^j\) before estimating aliases leaves \(q^\ell\), so Cauchy–Schwarz costs at most \(Bq/((N+j)\sqrt{1-q^2})\). The omitted coefficients of \(V+\Gamma\) in stationary mode add less than \(10^{-35}\) even on removing all damping, by the ratio estimate of Section 570. In the hidden range, the positive known coefficients can only help the strict lower bounds. The numerical test explicitly verifies \(T_a>B\) from 2048 through 2300, then the cubic bound applies. At 2048 the narrow interval between 224381 and 224382 matters. All 1,823 signed allowances exceed 4.34 and the two quoted individual bounds hold. The derivative budget here is valid without any restriction on the retained head.

**Lines 241–244.** The implementation [oracle116](../computations/oracle116.py) checks real Fourier data by requiring each imaginary ball to contain zero. Truth of the physical samples and norm is still an input. The opposite-sign stress tests use a positive unfavorable coefficient at 225 and a negative one at 226. The favorable-head test would be inadmissible for a full-energy test, so it usefully distinguishes the two algorithms. The saved tuned grid supplies \(V+\Gamma\) only.

## 4. Theorem 158, lines 249–284

**Lines 249–254 and 267–273.** With \(e_a=(w_{a+4}x_{a+4}-U^*_{a+4})/b\), the comparison hypothesis concerns \(H-\Gamma\). Its derivative weight is \(a(a+1)(a+2)/D\). Relative to the weight at \(N\) it grows by at most \((a/N)^3\). Squaring after decay of order eleven gives exponent sixteen. The \(a=N\) term is one. The integral after this first term is bounded by \(N/15\). The resulting numerical product is below 216316. The geometric correction must be restored here, with the ratio estimate in Section 570 giving even a differentiated tail norm below \(10^{-30}\). The available slack below 224381 is ample.

**Lines 255–263 and 275–281.** The contour estimate now bounds \(H\) directly before multiplication by \(s(a)\). Its index is \(m=a+2=2050\) at the cutoff. The beta integral is \(10!/(m)_{11}\), with factors 2040 through 2050 at the first index. Both listed outer contributions and the listed jump contribution are below .055 there. The outer decay follows by comparing successive ratios since \(\rho>(1+1/N)^{11}\). The normalized falling product is \(\prod_{i=-8}^{2}(1+i/a)\). The factors with offsets \(\pm1,\pm2\) pair to \(1-i^2/a^2\) and each remaining nonconstant factor increases. This yields the required power decay. A polynomial of degree **2049** can actually be removed in this outer norm if the estimate is used only on this tail. One must retain the original degree 226 when applying the corresponding argument down to 229 in Theorem 152.

**Lines 283–284.** The change of jump allowance is \(1.7\cdot10^{38}/(4\cdot10^{29})=4.25\cdot10^8\). The width of either sufficient collar is an additional requirement beyond the inherited small collar. Knowing the asymptotic order of the remainder gives no control on its constant at degree 2048.

**Derivative-only extremum.** Define \(J_0=\sum_{a\ge N}(a s(a)(N/a)^{11})^2\). For \(|e_a|\le t(N/a)^{11}\), the worst \(\|(P_N H)'\|_2\) is obtained coordinatewise by the positive extremizer, since \(\Gamma_a>0\). The threshold for a universal bound of 224381 therefore lies between \((224381-10^{-30})/\sqrt{J_0}\) and \(224381/\sqrt{J_0}\). The checker sums through \(4N\), enclosing the rest by \((N s(N))^2 N/(15\cdot4^{15})\). This locates the threshold in \((.1143194280,.1143194282)\). Finite truncations give the same supremum. Direct alias estimates give substantially larger allowances because they dispense with the intermediate derivative budget.

## 5. A sharp coefficient alternative at the original grid

Keep \(N=2048,\ q=r^N=.041\), the signed measurements of Theorem 157, and the original comparison amplitude. Take
\[
 t_*=U(N)\in(1.3381221,1.3381223).
\]
For a real exponent \(p\) suppose that
\[
             |e_a|\le t(N/a)^p\quad(a\ge N),\qquad 0\le t<t_* .
\]
For all such \(t\), the one-sided measurements \(d_{225}(H)\le4.34\) and \(d_j(H)\ge-4.34\) for \(226\le j<N\) force onset at 230 exactly for
\[
                  p\ge p_*,\qquad 3.15495<p_*<3.15499 .
\]
The amplitude restriction is sharp for this implication. At \(p=4\) even tolerance 4.44 suffices and at \(p=11\) tolerance 4.49 suffices. Sharpness refers to the unrestricted comparison class. All failures can be demonstrated by an error supported on finitely many indices, preserving every prescribed low coefficient through \(a=224\) and the eleven-term asymptotics.

For \(p\ge1\) the minimum of \((a/N)^p U(a)\) for \(a\ge N\) is attained uniquely at \(N\). To see this, view each parity separately as a smooth positive function. By logarithmic differentiation,
\[
  a|U'(a)|\le\frac{N}{N-7}\sum_{j=1}^{10}\frac{j c_j}{(N+2)_j}<\tfrac12 .
\]
Every denominator has factors at least \(a-7\), and the final inequality holds separately for both parities by the interval check. Since \(U(a)>1\), the scaled function is strictly increasing on each branch. The direct inequality \((N+1)U(N+1)>N U(N)\) settles the comparison between branches. Thus \(U(a)+e_a>0\), giving every sign from degree \(N\) onward.

For retained bins write \(\sigma_{225}=1\), \(\sigma_j=-1\) otherwise, and
\[
 A_j(p)=\sum_{\ell\ge1}q^\ell s(j+\ell N)(N/(j+\ell N))^p,
 \qquad G_j=\sum_{\ell\ge1}q^\ell\Gamma_{j+\ell N}.
\]
Here \(0<G_j<10^{-35}\). The alias contribution of the remote coefficient errors is bounded by \(t A_j(p)\) after dividing the observation by \(r^j\). Explicitly, since \(h_a=s(a)e_a+\Gamma_a\),
\[
 \sigma_j h_j\le r^{-j}\sigma_j d_j(H)+t A_j(p)-\sigma_j G_j .
\]
The desired signs are \(\sigma_j h_j\le m_j\) at 225 and \(\sigma_j h_j<m_j\) elsewhere. Therefore a common allowable data tolerance is
\[
                 \min_{225\le j<N} r^j\{m_j+\sigma_jG_j-t_* A_j(p)\}.
\]
The strict inequality \(t<t_*\) covers equality at any minimizing row. Each displayed row is strictly increasing and continuous in \(p\) by termwise comparison and locally uniform geometric domination. Define \(p_*\) by
\[
             r^{225}\{m_{225}+G_{225}-t_* A_{225}(p_*)\}=4.34 .
\]
The endpoint tests bracket this unique root even when the entire geometric alias is treated as an error of either sign. Every other row exceeds 4.34 already at \(p=3\). For \(p\ge2\) the checker uses the first 12 terms of \(A_j\), with the rest bounded by the 13th term divided by \(1-q\) because \(s(a)a^{-p}\) decreases. This also proves the claims for 4 and 11.

If \(p<p_*\), choose \(t<t_*\) close enough to the threshold that the first row fails strictly. For a sufficiently long but finite initial block of aliases in this residue set \(e_{225+\ell N}=-t(N/(225+\ell N))^p\), and use zero elsewhere on the tail. Fit \(h_{225}\) to \(d_{225}=4.34\) and the other retained head coefficients to zero measurements. The first coefficient then exceeds \(m_{225}\) and defeats the proposed onset. Every row fit is possible independently since \(r>0\). At \(t=t_*\), set only \(e_N=-t_*\) on the tail. Then \(x_{2052}=0\), while the changed tail mode falls in residue zero and the retained head can be fitted to zero data. This proves both sharp statements.

## 6. A criterion with no prescribed decay rate

Even \(|e_a|\le1\) on the same tail suffices with signed tolerance 3.81. Indeed \(U(a)>1\) strictly for each degree. For the retained bins use the exact finite expression
\[
 A_j(0)=s(j)\frac q{1-q}
 +\frac{N(2j+3)}D\frac q{(1-q)^2}
 +\frac{N^2}D\frac{q(1+q)}{(1-q)^3}.
\]
The verifier checks all row allowances strictly above 3.81. The constant 1 is sharp because \(U(a)\to1\) along odd degrees. For any larger bound, take \(a=\ell N+1\) so large that \(U(a)\) is below that bound. Set \(e_a=-U(a)\) and all other tail errors zero. Fit the head to zero retained data as above. Then \(x_{a+4}=0\) on a hidden row. The argument uses only absolute convergence on the interior circle, which follows even for bounded \(e_a\).

## 7. Consequences for the contour bound of Theorem 158

At \(p=3.156\), the derivative estimate can be bypassed entirely. Using the corrected slit regularity and \(E\) modulo polynomials of degree at most **2049**, the following pairs suffice for the original one-sided grid test at 4.34.

| Radius | Upper bound on \(E\) | Upper bound on \(\sup Q\) |
|---:|---:|---:|
|1.00155|\(7\cdot10^{10}\)|\(2.1\cdot10^{39}\)|
|1.006|\(6\cdot10^{14}\)|\(2.1\cdot10^{39}\)|
|1.10|\(2\cdot10^{94}\)|\(2.1\cdot10^{39}\)|

Both terms of the contour estimate in Section 577 are below .668 at degree \(N\) and decay at least as \((N/a)^p\). For the outer term use \(\rho>(1+1/N)^p\), and for the jump term use the stronger power eleven. The contour estimates \(e_a+Cg_{a+4}\). Passing to \(e_a\) adds less than \(10^{-35}(N/a)^p\), by the geometric ratio \(g_{n+1}/g_n<A/(R_g(n-1))\) and the small value at \(a=400\). The new amplitude bound \(1.336+10^{-35}\) is below \(t_*\).

## 8. A separate route from the first derivative of the log multipliers

There is also a criterion requiring only the leading multiplier derivatives in the analytic estimate. The ten further endpoint terms enter solely in the grid weights. Let \(g\) denote the leading-log-subtracted function of Section 541 and let \(E_0\) denote its normalized outer \(L^2\) norm modulo polynomials of degree at most **2050**. Assume the contour and one-sided regularity as in Sections 541 and 566, and \(P_++P_-\le 1000b\) for the two multiplier derivative bounds on the full segments. Each of the following pairs suffices with the signed grid observations at tolerance 4.34.

| Radius \(\rho\) | Upper bound on \(E_0\) |
|---:|---:|
|1.0005|\(5\cdot10^5\)|
|1.001|\(10^6\)|
|1.006|\(2\cdot10^{11}\)|

Indeed \(k=a+3\), so all relevant \(k\) are at least 2051. The coefficient bound in Section 541 therefore applies after subtracting any polynomial of degree at most 2050 and using normalized Cauchy–Schwarz on the outer part. Multiplying by \(k/b\) and restoring the alternating sign gives
\[
 \left|w_{a+4}x_{a+4}/b-u_0(a)\right|
 \le D_a:=\frac{1000}{a+2}+\frac{(a+3)E_0}{b\rho^{a+3}}.
\]
The factor \(k\) is essential because the Taylor coefficient in Section 541 has denominator \(k!\) while the weighted physical coefficient has denominator \((k-1)!\). The bounds \(D_N<1\) and \(\rho>1+1/(N+3)\) imply all hidden signs directly.

Write \(J_a=U(a)-u_0(a)>577/(a+2)\) and \(W_j=A_j(0)\). For \(j=225\) take \(f=q s(N+j)\). Because all aliases have the same parity, \(J_a\) decreases along the row. The adverse alias after radial division costs at most
\[
 f(D_{N+j}+J_{N+j})+(W_j-f)(D_{2N+j}+J_{2N+j}).
\]
The geometric term helps this upper-sign test. For \(j\ge226\), the known corrections help instead. The adverse alias costs at most
\[
 W_j\left(D_{N+j}-\frac{577}{N+j+2}\right)+10^{-35}.
\]
Here \(D_a-577/(a+2)\) is positive and decreasing. The verifier checks \(r^j(m_j-\text{debit})>4.34\) in every case. This argument uses neither a remote derivative energy nor an order-eleven remainder constant. Its physical inputs, including the outer norms of \(g\) rather than those of \(D_*\), still need proof.
