# Audit of Theorems 224–228 and the exact weighted radius

[224–225](../paper/Euler123.tex) · [226–227](../paper/Walk123.tex) · [228](../paper/Energy123.tex) · [Independent arithmetic](../computations/walkcheck124.py) · [Output](../computations/walkcheck124.log)

The five results survive this review under their stated premises. The distinctions between physical asymptotics, sharpness for arbitrary comparison sequences, and the information available at order 247 matter. Below, line numbers refer to the preserved edition 123 sources.

The main new result is an exact formula for the least two-sided difference norm that reaches the weighted threshold \(T=24.2469\). The infinite problem reduces to one scalar equation with a unique root. Finite computation with 1926 increments on each parity changes the sharp radius by less than \(4\cdot10^{-11}\), uniformly in the anchor boxes used here. This controls the error due to truncation of the comparison problem. It does not bound the physical difference norm.

## 1. Independent numerical inputs

Run `python -B walkcheck124.py` from the [computations directory](../computations/README.md) with assertions enabled. The checker uses only the Python standard library. It reads the earlier [endpoint intervals](../computations/endpoint111.log), [model amplitudes](../computations/diag114-34.txt) and [physical intervals](../computations/allorders122.log). The endpoint identification and analytic assumptions in [Sections 539–540](../paper/Endpoints111.tex) and [Section 560](../paper/FurtherReviewed116.tex), together with the finite sign calculation and its [interval transfer](../paper/Recover123.tex), remain inputs. The arithmetic neither imports another checker nor relies on the old numerical proposals.

* Alternating arctangent bounds in Machin's formula enclose \(\pi\). Interval endpoints are rational throughout. Large iterated products are rounded in the indicated direction to multiples of \(10^{-45}\). Candidate fractional powers of a rational number are accepted only after both endpoints pass exact integer comparisons of 50th powers.
* At fixed parity each unknown amplitude has **one** interval. For \(k\ge1\) enclose \(2^k\pi^{2k-1} h_{n,k}^*/b\) by the exact decimal model and the Section 560 relative error \(10^{-7}\). The zeroth normalized term equals one for odd \(m\), and \(1+2K/b\) for even \(m\). Compute the geometric factor with exponent \(m+1\) in \(A/R_g\), one further \(R_g\) in the denominator, and the factor \(1/(b\,m!\,(m+2)^{3/2})\).
* The measured physical part in \(d_m\) is \(X_{m+2}\,227\cdot226/(m(m-1))\). Reading \(X_m\) instead, or multiplying by the reciprocal scale, would move the apparent sign change. No precision beyond the printed radii of [allorders122](../computations/allorders122.log) is presumed in these input boxes.

## 2. Theorem 224

**Euler123, lines 4–20.** The last six residuals claimed to decrease are \(d_{239},\ldots,d_{244}\). The separate intervals are strictly ordered. The matrix uses moments with spacing two and indices \(j+2(a+b)\), so its largest required \(m\) is 242. A positive measure on the entire real line with these moments would integrate \((\sum v_at^a)^2\) to the displayed quadratic form. Neither support in a positive interval nor moment determinacy is needed.

**Lines 22–38.** The slope in \(c\) has **positive** sign for the individual residual since \(G_n\) is subtracted in the margin \(C_m\). A quadratic form can have either slope. At .04829 the two witnesses have strictly negative values, respectively below \(-.0164,-.0111\), and slopes respectively greater than 610 and less than \(-50\). Extrapolate the first to the left and the second to the right. There is no unresolved equality point. For starts 227 through 230 the other witness has negative slope and passes the four displayed strict intervals at .0485.

**Lines 39–47.** I recomputed the sixteen matrix products directly for each test. For each unknown amplitude first collect its exact factor \(\sum_{a,b}v_av_b/(j+2a+2b)_k\). Treating every entry of the Hankel matrix as an independently uncertain amplitude would lose the cancellations. The arithmetic also checks the two numerical slopes, for which the earlier checker asserted only signs and printed the values. The conclusion excludes these moment starts. It does not exclude later starts, signed measures, or positivity of individual residuals.

## 3. Theorem 225

**Euler123, lines 52–75.** If \(d_m\propto 1/(m)_{11}\) on one parity, then \(\Xi_m\propto1/(m-5)_6\). The ratio of its successive values is \(q_m\). Thus the recurrence indeed removes that term. The denominator in \(\Xi_m\) contains the five factors starting at **246**, including when \(m=245\).

**Lines 77–91.** Expanding \(m(1-q_m)\) gives the stated positive correction to 12. The off-diagonal coefficient is \(-mq_m/2\), so the bound \(2uv\le u^2+v^2\) is used with the reversed inequality after multiplication. At the last two indices one can subtract nonnegative missing charges to obtain a lower bound. At the beginning \(y_{243}=y_{244}=0\) eliminates the initial charges. The remaining diagonal is at least \(m/2-(m-12+m+2-12)/4=11/2\). This argument works also for \(M=245\). If the finite norm of \(y\) vanishes there is nothing to divide by. Otherwise Cauchy–Schwarz proves the finite inequality. The given decay implies \(\Xi_m=O(m^{-6})\) and \(r_m=O(m^{-5})\), allowing passage to infinity.

**Lines 96–111.** The six factors in the product for \(q_m\) are positive and each is at most \(1-2/m\). Products along one parity telescope after replacing each by that majorant. Squaring yields exponent 12. Integrating the decreasing majorant over \([0,\infty)\) gives \(k/22\) per squared seed because the sum starts at the first step, excluding the seed. Adding the seeds here would invalidate 4.18. On \(m\ge246\), each factor \((m-i)/(246-i)\) for \(0\le i<5\) is at least \(m/246\). Thus \(\mathcal D_{246,4.21}\le\|\Xi\|_2\) on the indicated domains. The constants give \(4.18+20<24.2469\). The separate sign premise through 247 covers the missing index.

**Lines 113–124.** For \(m\) strictly in the untapered region, \(q_m(1-2/m)^{-1/2}=1-11/m+O(m^{-2})\). The two left edge terms cost \(O(1)\) in squared norm independent of \(M\). The taper changes by at most \(2/M\) along each parity even at its endpoints. Thus the entire taper and the last two residuals cost \(O(1)\), leaving \(\log M\) as claimed. For every fixed \(M\) the test solution eventually equals \(h\). A common decay constant for the entire sharpness family was never required.

**Lines 126–134.** At the delayed slot the inner derivative sees index \(m-2\). This gives \((m-11)(m-12)\). The outer derivative supplies \(m(m-2)(m-3)(m-4)\) after the shift. Combining the factors reproduces both terms in the definition of \(r_m\). The program checks the resulting identities after clearing denominators, at more distinct integers than their degrees. Parseval identifies a target norm. The physical estimate of this norm remains open.

## 4. Theorems 226–227

**Walk123, lines 4–29.** The energy in a finite prefix is strictly below \(B^2\), so \(nB^2=a_n^2\) is safe for an open ball. If a single inequality fails, the flat prefix of length \(n\) costs \(a_n^2/n<B^2\) and reaches exactly zero. For a closed ball the comparison must be strict at every finite \(n\). Demanding that an unattained infimum also be strictly larger could be too strong. The Lean declarations `sharp` and `failure` in [Walk123](../lean/Walk123.lean) include the open-ball equivalence and the explicit witness.

**Lines 31–41.** The one-sided version applies the lower bound \(\sum v_i\ge-\sum v_i^-\) before using Cauchy–Schwarz or the supremum bound. It does not require the positive part to be summable. For the lower obstruction the original flat prefix already consists entirely of losses. With the supremum norm its cost is \(a_n/n\).

**Lines 46–61.** Use \(J=13\) in the all-fixed-orders expansion of Section 540. After multiplication by \(k=(n-1)\) in the factorial normalization, the remainder is \(O(m^{-13})\). After subtraction through degree ten and multiplication by \((m)_{11}\), terms eleven and twelve become a parity constant and a constant divided by \(m-11\), respectively. The error is \(O(m^{-2})\). The geometric correction is negligible at that scale. Subtracting the value two slots earlier cancels the constant and costs \(O(m^{-2})\). The differential operator must act before the multiplication by \(1-z^2\).

**Lines 63–88.** For \(m=j+2n\), \(\phi_m(C_m+d_m)=\phi_m C_m+Z_j+\sum_{i=1}^n u_{j+2i}\). The two parities share one total budget. Bounding either prefix by the entire budget is valid, and a witness on just one parity realizes the smaller threshold. The class \(d_m=O(m^{-11})\) alone does not imply \(u_m=O(m^{-2})\). The latter statement used the stronger **physical** asymptotic expansion. No enhanced decay is used for sufficiency in the abstract comparison.

**Lines 93–115.** I compared squared margins divided by \(n\), and margins divided by \(n\), on every applicable index through 599. Strict separation between each winning upper endpoint and each other lower endpoint proves uniqueness. At 600 the geometric debit is less than .01. Its successive ratio is below \(100/(m+1)\) thereafter, while all correction terms are positive. Since \(n<m\) and \(\phi_m/m\) increases, the common tail bound exceeds 1534. The two sharp active indices are 261 and 279. The even-channel competitors are 262 and 280. The sixteen measured declines at 229–244 pass independently. The sharp witnesses have zero subsequent increments, giving bounded \(Z\) and hence admissible \(d\). Their first odd step need not respect extra measurements at 245.

**Lines 117–128.** For the physical sequence the \(O(m^{-2})\) decay justifies absolute convergence of the high modes and radial boundary passage. Subtracting a polynomial of degree at most 244 leaves those coefficients unchanged. The measure in both boundary norms is \(d\theta/(2\pi)\). Neither a finite sample maximum nor an unquantified decay constant would prove the required integral estimate.

### What one more observation buys

If \(X_{247}>28.39\), then the already proved \(C_{245}<24.6662\) gives \(d_{245}>-.32\). The outward-printer argument of Section 675 gives the stronger inequality \(X_{247}>29.5470\) under its own premise. This step does not use the additional midpoint premise of Theorem 229.

Start at 244 and 245 and charge \(u^-\) from 246. All odd margins with the lower substitute \(Z_{245}=-.32\phi_{245}\) have costs greater than 1533.467 and 419.147 respectively. This is checked below 600. Beyond that index use \((.99\phi_{600}-.32\phi_{245})/600>1534\). The even optima at 262 and 280 give the exact open radii, in \((1533.424,1533.467)\) and \((419.139,419.147)\). Either a square norm at most 1533 or individual losses at most 419 therefore suffices under this observation. The same even-channel witnesses establish sharpness with both anchors fixed.

## 5. Theorem 228

**Energy123, lines 4–19.** The odd increment at 245 enters later odd states. Its own output weight is zero since \(\mathcal D\) starts at 246. Dropping the increment at 245 would change the feasible set. The two anchors belong to the positive boxes
\[
92.97320<Z_{243}<92.97373,\qquad 92.38360<Z_{244}<92.50765 .
\]
These are outward consequences of the original data, including the scale and all eleven amplitudes. Using just the rounded seed display in the old log would lose substantial resolution.

**Lines 21–36.** Each falling-factorial ratio \((M+2k-i)/(M-i)\) is at least \(1+2k/M\). Hence the weight ratio is bounded by \((1+2k/M)^{8.42-22}\), which is smaller than the stated majorant. With \(f(x)=(1+2x/M)^{-13}\), the integrals of \(f\) and \(xf\) over \(x\ge0\) equal \(M/24\) and \(M^2/528\). On \([k-1,k]\), \((1+x)f(x)\ge k f(k)\). This explains the extra copy of \(S\) in the first moment \(T_1=S+w_M M^2/528\). Finally \(Z_{M+2k}^2\le2Z_M^2+2k\sum_{i=1}^k u_{M+2i}^2\). The terminal site itself belongs to the finite sum. The tail starts one step later.

**Lines 38–60.** The square identity has the correct sign and the denominator must stay positive. A separate linear recurrence, derived below, verifies strict positivity and the resulting bounds with terminal penalty \(2S\) at 1199 and 1200. Each parity uses 478 increments. The term \(2T_1\) charges *only* the increments after the terminal site. The two parities therefore recombine with one coefficient \(\lambda\) on the total energy. Rounding the two loads and anchors prematurely is unnecessary. The new calculation certifies the implication directly with rational inequalities.

**Lines 62–75.** Changing the terminal penalty to zero applies only to the construction of the lower example. The witness in [green123](../computations/green123.py) uses midpoints as proposals, then bounds the energy and objective afresh. A prefix sum of nonnegative contributions is a lower bound on the infinite output, so no omitted positive term can spoil the obstruction. The first odd state also satisfies the original \(X_{247}\) interval. Continuing with zero increments keeps \(Z\) bounded. The independent witness below gives a smaller cost, by a different calculation, for that same original interval. A later, stronger observation can exclude the worst case.

**Lines 77–87.** The original relative width is \(.036/289.87<.00013\). It concerns the radius for reaching the specified weighted threshold. Large positive increments can only increase the signed margins. Consequently the counterexample disproves a stronger universal norm implication without providing any failing physical sign. [Bellman123](../lean/Bellman123.lean) handles the finite square and telescope and the conditional arithmetic step. The new [Down124](../lean/Down124.lean) handles the open one-sided energy condition and the closed uniform condition, including a finite equality witness. Neither component verifies the physical hypotheses or all infinite-dimensional claims below.

## 6. The exact weighted radius as a scalar problem

Use the two parity chains \(j=243,244\). Write \(z_j=Z_j\), \(w_{ji}=w_{j+2i}\) and \(u_{ji}=u_{j+2i}\) for \(i\ge1\), and put \(\tau=24.2469\). Let \(R_*\) be the least norm of increments in the real comparison class reaching \(\mathcal D_{246,4.21}\ge\tau\). Thus a ball of radius \(R_*\) is safe with strict input inequality and unsafe if closed. The following proof also verifies attainment.

Define real operators and vectors on the two copies of \(\ell^2\) by
\[
 (Lu)_{ji}=\sqrt{w_{ji}}\sum_{k=1}^{i}u_{jk},\qquad
 c_{ji}=\sqrt{w_{ji}}z_j,\qquad H=L^*L,\quad b_0=L^*c,\quad \mu=\|H\|.
\]
Here \(L\) and \(b_0\) are local symbols, unrelated to the physical logarithmic amplitudes. Then \(\mathcal D^2=\|Lu+c\|^2\). Since \(w_{ji}=O(i^{-13.58})\), \(L\) is Hilbert–Schmidt by \(\sum_{ji}iw_{ji}<\infty\). All entries of \(H\) within each block are positive. Both blocks of \(b_0\) are strictly positive even at the first odd input.

For \(\lambda>\mu\), define \(v_\lambda=(\lambda I-H)^{-1}b_0\). The Neumann series gives strictly positive components strictly decreasing with \(\lambda\). Also \(\lambda v_\lambda=L^*(Lv_\lambda+c)\), and
\[
 \sum_{j,k}|(L^*y)_{jk}|
 \le \sum_{j,i}i\sqrt{w_{ji}}|y_{ji}|
 \le\left(\sum_{j,i}i^2w_{ji}\right)^{1/2}\|y\|.
\]
Thus \(v_\lambda\in\ell^1\), its resulting states stay bounded, and the residual has admissible decay. This last step is needed because arbitrary \(\ell^2\) increments need not have bounded partial sums.

There is a unique \(\lambda_*>\mu\) with \(\|Lv_{\lambda_*}+c\|=\tau\). Indeed the squared norm is continuous and strictly decreasing. At infinity it tends to \(\|c\|^2<2\cdot94^2\cdot.001<\tau^2\) by the mass estimate below. As \(\lambda\downarrow\mu\), take a nonnegative unit eigenvector \(p\) for the largest eigenvalue of the compact positive operator \(H\). Such a vector exists because taking coordinatewise absolute values cannot decrease its maximal Rayleigh quotient. Then \(\langle p,v_\lambda\rangle=\langle p,b_0\rangle/(\lambda-\mu)\) diverges, and \(\|Lv_\lambda\|^2\ge\mu\langle p,v_\lambda\rangle^2\).

Writing \(v=v_\lambda\), the exact identity
\[
 \|Lu+c\|^2=\|c\|^2+\langle b_0,v\rangle+\lambda\|u\|^2
       -\langle(\lambda I-H)(u-v),u-v\rangle
\]
gives both the necessary and sufficient directions. Equality is unique at \(u=v\). In particular
\[
 R_*=\|v_{\lambda_*}\|,\qquad
 R_*^2=\max_{\lambda>\mu}
   \frac{\tau^2-\|c\|^2-\langle b_0,v_\lambda\rangle}{\lambda}.
\]
The formula is sharp for the original additional \(X_{247}\) interval as well. Indeed the checker proves \(\mu>.004\) by testing 18 equal even increments of unit total squared norm and retaining outputs only through 348. Both weight masses are below .001. Thus
\(0<v_{\lambda_*,243,1}<\sqrt{.001}\,\tau/.004<192\).
Consequently \(0<Z_{245}<286\), \(28<X_{247}<33\), and the old interval \([24.97,35.03]\) is respected. No claim is made here for the tighter interval requiring outward printing.

## 7. Independent finite computation and truncation error

Restrict both inputs and outputs to the first \(N=1926\) positions on each chain. Denote the corresponding least norm by \(R_N\). The same proof applies with finite matrices. A shorter chain is also sufficient for the original upper certificate. For a proposed \(\lambda\), set \(P_N=1,\ q_{N+1}=0\), and descend by
\[
 q_i=q_{i+1}+w_{ji} P_i,\qquad P_{i-1}=P_i-q_i/\lambda .
\]
Use the same formula with \(q_{N+1}=2S\) for the original terminal penalty only. Here \(S\) is the tail-mass upper bound, and that terminal substitution simply adds \(2S\) to the final output weight.

When all states \(P_i\) are positive, the increments \(v_{ji}=z_j q_i/(\lambda P_0)\) yield states \(z_jP_i/P_0\) and solve \((\lambda I-H_N)v=b_{0,N}\). Positivity of the increments and forcing implies \(\lambda>\|H_N\|\) by pairing with a nonnegative top eigenvector. The nonzero mass at a later odd site is essential in this argument. For a loaded chain this reasoning uses its loaded matrix. The ratio \(q_i/P_i\) equals the total backward load at site \(i\), and the previous load \(q_i/P_{i-1}\) is exactly the rational update of Theorem 228. In particular \(P_{i-1}>0\) proves the denominator test independently. The constant in the square identity is
\[
 S_\lambda=\|c_N\|^2+\langle b_{0,N},v\rangle
 =\sum_j z_j^2\,q_{j1}/P_{j0}.
\]
The finite test uses directed integers for every subtraction and division. The energy of \(v\) and the output of \(v\) are summed separately.

For any \(\|u\|\le290\), each omitted state after \(k\) more steps satisfies \(Z_{M+2k}^2\le2z_j^2+2(N+k)\|u_j\|^2\). At \(M=4095,4096\), take \(s,t\) to be the respective maxima of the two masses and first moments from Section 685. The total omitted squared output is bounded by
\[
 \Delta=2\{2\cdot94^2 s+(Ns+t)290^2\}<8\cdot10^{-11}.
\]
The following comparisons use the lower and upper corners of the anchor boxes. All proposed decimal values of \(\lambda\) are exact rational inputs.

| \(\lambda\) | Anchors | Verified result |
|---|---|---|
| .00610924757 | Upper | \(S_\lambda+\lambda(289.870153)^2+\Delta<\tau^2\) |
| .0061088715168 | Lower | \(\|v\|<289.893857,\quad \|L_Nv+c_N\|>\tau\) |
| .006108868098 | Lower | \(\|v\|<289.89523,\quad \|L_Nv+c_N\|>24.247\) |

The upper comparison uses monotonicity of \(S_\lambda\) in each positive anchor. The two lower witnesses are held fixed while the anchors increase, so their positive states can only grow. The first odd step is below 192 in both cases. Continue with zero increments. This proves
\[
 \boxed{289.870153<R_*\le R_N<289.893857}.
\]
For the intrinsic error take the infinite optimizer and truncate its increments. Its retained output is at least \(\tau^2-\Delta\) in squared norm. Apply the finite square identity with the exact finite optimizing multiplier \(\lambda_N>.004\). It gives
\[
 0\le R_N^2-R_*^2\le \Delta/\lambda_N,\qquad
 0\le R_N-R_*<4\cdot10^{-11}
\]
since \(R_N+R_*>579\). This comparison works for each exact anchor pair, with no assertion that the two anchors can independently attain all corners.

## 8. An explicit formula accurate within three millionths

For \(N=1926\) and \(\lambda=.006109\), define \(g_j=q_{j1}/P_{j0}\) by the unloaded finite recurrence. The verified values satisfy
\[
 \lfloor10^{16}g_{243}\rfloor=50283149468902,\qquad
 \lfloor10^{16}g_{244}\rfloor=36388323501759.
\]
Put \(r^2=(\tau^2-S_\lambda)/\lambda\) with \(S_\lambda=\sum_j g_jz_j^2\). Uniformly over the stated boxes,
\[
             r-4\cdot10^{-11}< R_* < r+3\cdot10^{-6}.
\]
Indeed \(r\le R_N\). For the other direction take \(u=(r+e)v/\|v\|\) with \(e=3\cdot10^{-6}\) and \(v=v_{\lambda,N}\). The program verifies \(289.842<\|v\|<289.970,\ 289.870<r<289.894,\ S_\lambda<76\). The slack in the square identity is
\[
 \left(1-\frac{r+e}{\|v\|}\right)^2\langle b_{0,N},v\rangle
  <76(.101/289)^2<2\lambda\cdot289 e.
\]
The increase in \(\lambda\|u\|^2\) exceeds this slack. Thus the weighted threshold is crossed and the upper estimate follows. The remaining numerical spread in the wider box for \(R_*\) mainly reflects uncertainty in the anchors. Improving this comparison does not in itself estimate the physical norm. The positive direction of the extremizer explains the advantage of testing only harmful changes in the direct sign argument.
