# Radial tests, the unique price index and a sharp interior alternative

This review uses the line numbers of [Chord127.tex](../paper/Chord127.tex) and [Balance127.tex](../paper/Balance127.tex). [Independent ball checks](../computations/pricecheck128.py) and [output](../computations/pricecheck128.log) accompany the proofs. Run `python -B pricecheck128.py` in the [computations directory](../computations/README.md) with python-flint and assertions enabled. The checker reads the two archived length-5000 data sets and the four-order transform log with fixed SHA-256 digests. It does not import the comparison programs, rerun the long trajectories or certify the branch and replacement premises.

**Verdict.** Theorems 266–271 survive under their stated inputs, taking the model holomorphic on a disk of radius larger than \(R\), and retaining the two-cut regularity, symmetry and physical identifications. The location in 271 can be made exact. There is also an obstruction to proving onset by the unmodeled projected tests. Under the final residual and replacement premises of Section 747, those tests already exceed budget on the first three frequencies. This leaves the model, the mean absolute value tests and a new interior criterion below. No upper bound for the full physical remainder is supplied here.

## 1. Theorems 266–269

**266, lines 4–18.** Here \(k=m+1=n-1\), \(s=2^{-236}\), \(\delta=2s\), \(R=e^s<1+\delta\), \(P=\mathcal D/b\). For \(k\ge250\) its Taylor coefficient is \(d_{k-1}/k\). The remaining differentiated logarithm in Section 566 is \(O(u^{10}\log u)\) apart from a regular term. Thus the primitive has a continuous inner trace even at the tips and bounded bank limits at \(R\). One can also use \(d_m=O(m^{-11})\) from Section 560 for absolute convergence of the high inner traces. The outer values at the two crossings are immaterial to the Fourier integrals. The displayed \(\mathcal A\) is a seminorm, with a larger nullspace than the low modes alone.

**266, lines 20–38.** Write \(G_\nu\) for the primitive jump associated to the parity \(\nu=m\bmod 2\) of the differentiated density. Moving the Taylor circle out gives the outer integral **plus** the slit contribution. At the negative slit the derivative along the ray reverses sign, compensated by the change in coefficient parity in Section 736. Write
\[
 J_k(a)=\frac1b\int_0^a G_\nu(u)(1+u)^{-k-1}\,du,\qquad J_k=J_k(R-1).
\]
The oriented slit contribution is \(J_k\) in the Taylor coefficient. The outer Fourier coefficient is therefore \(R^k((d_m-M_m)/k-J_k)\). A pole of the model between the circles would invalidate this step. At log radius zero the slit contribution is zero. Subtraction and division by \(s\) give
\[
 \Re\widehat V(k)=\gamma(ks)(d_m-M_m)-e^{ks}J_k/s,\qquad V=(F_s-F_0)/s .
\]
If \(d_m\le-C_m\) then this is strictly below \(-1\) by \(C_m>1\), \(M_m\ge0\), \(J_k>0\). Both the projected norm and each low-mode-subtracted mean absolute value dominate its magnitude. A single choice of the low polynomial giving the bound suffices. The prefix through 250 is essential for beginning at 250.

**267, lines 43–78.** The coefficients of the two stencils follow by the factors \((1-e^{-kh})^2\) and \(e^{ks}+e^{-ks}-2\), with the slit debit only in the latter. Both multipliers are positive. The sign of \(g'\) is that of \(1+2x-e^x\), which changes once for \(x>0\) by strict concavity and initial positive derivative. At \(a=\log(1+\sqrt2)\), \(e^{-a}=\sqrt2-1\) gives \(g(2a)=g(a)\) exactly. This identity needs the algebraic calculation, since overlapping balls alone would not prove equality. The derivative signs at \(a,2a\) are opposite, so moving the left end in either direction strictly decreases the smaller of the two endpoint values. Each \(h_j\) covers the closed band \([250\cdot2^j,250\cdot2^{j+1}]\), with 227 such bands and no missing last endpoint. The next band starts at \(ks=250/512\) and \(f(x)\ge x\) by the positive series. The optimality concerns a continuous ratio-two band for the raw multiplier. Integer coverage or actual reserves pose different problems.

**268, lines 83–119.** The positive series for \(f\) proves strict increase and unboundedness. The exterior test covers \(ks=z\) as well as \(ks>z\). A continuous front \(K\) can advance at most to \(Kr\), attained with \(h=l/K\). Order a finite cover by adjoining intervals that extend the covered front to justify this bound for arbitrary overlaps. The formula includes zero tests if \(250s\ge z\). On integers an interval covering the least uncovered point \(K\) can be exchanged for \([K,rK]\) without losing any later covered integer. Taking \(\lfloor rK\rfloor+1\) handles exact integral hits. The checker proposes inverse values by Newton iteration, then proves them by directed endpoint comparisons on the two branches and for \(f\). It checks \(250r^{N-1}s<z<250r^Ns\) and every floor and stopping comparison separately for all nine examples. The matching counts \(232,183,123,85,66,35,27,17,11\) exclude the one exterior test. No assertion of equal counts at other thresholds is needed.

**269, lines 124–144.** Integrate \(D|\theta-\theta_{\rm mid}|\) on each one-sided continuous panel. The integral is \(Dl^2/4\). Radii of raw values enter with absolute stencil weights including the step denominator. The sharpness example is valid for the indicated information. Even a smooth transversal zero with nonzero derivative \(v'\) gives mean \(|v'|l/4+O(l^2)\) about the zero with \(D=|v'|+O(l)\). Such a zero can be arranged at a regular point by subtracting a constant and a first harmonic. The remaining arcs can be meshed with maximal step \(o(l^2)\) and bounded one-sided slopes, making their total overestimate negligible beside \(l^2\). For this last observation the primitive has bounded angular derivative on each closed side.

**Lines 146–160.** The integrated geometric model has derivative pole \(1/.95>R\). The historical discrepancies concern only the indicated measured ranges, as checked by [reviewcheck127.py](../computations/reviewcheck127.py). Adding \(-Bz^{250}\) changes \(d_{249}\) by \(-250B\) and leaves the jumps and all orders through \(n=250\) invariant. It preserves no asserted stationary recurrence. This distinction limits every sharpness or necessity claim below.

## 2. Theorems 270–271

**270, lines 4–32.** Fix \(P_0=0\), retain the whole physical cut, and allow real polynomial additions with all powers at least 250. At a failure the corresponding mode costs at least
\[
 H(k)=C_{k-1}\gamma(ks)+e^{ks}J_k/s .
\]
The minimum exists by \(C_m>1\) and growth of \(\gamma\). In the reverse construction one changes the failing Taylor coefficient to \(-C_{k-1}/k\). Each other high Taylor coefficient up to any fixed cutoff can independently cancel its own secant coefficient, since the multiplier on that Taylor coefficient is \(k\gamma(ks)>0\). Beyond the cutoff the old projected square tail tends to zero. This uses only a sequence of finite polynomials. Strict failure has the same infimum by a further arbitrarily small perturbation of the selected mode.

**270, lines 34–54.** Denote \(2\pi^2\) by \(D\), to keep \(A,B\) for the first two odd factorial numerators. In \(C_m\) the geometric debit is
\[
 \eta_m=\frac{.0485 D^{m+1}}{(.202895118378028313)^{m+2}b\,m!\,(m+2)^{3/2}} .
\]
The ratio of successive \(m\eta_m\) is below \(100/m\), and \(800\eta_{800}<10^{-380}\). All \(249\le m<800\) give \(C_m>2\). The leading even reserve has excess \(2K/b>10^{-7}\), larger than any trial excess under consideration. Both first corrections exceed \(577/m\) even after the debit for \(m\ge800\). Positivity of the other terms gives the lower bound \(1+(A-10^{-380})/k+ks/2\) on the odd \(m\) branch. Minimizing these two positive corrections gives the bracket's lower endpoint. At \(k=34\cdot2^{118}\) the ten terms suffice for the upper endpoint with the debit omitted. On \(k\le2K_0+2\), \(K_0=\sqrt{2A/s}\), use
\[
 0<e^{ks}J_k/s\le e^{ks}\frac{6.327\cdot10^{28}(2s)^{12}}{132bs}<10^{-740}.
\]
The factor 132 is \(11\cdot12\) from Section 751 and integration. The derivative of \(577/k+ks/2\) is negative on the left excluded ray and positive on the right one because its minimum is at \(K_0\sqrt{577/A}\). At both band edges the value exceeds \(1.15\cdot10^{-34}\).

**271, lines 56–83.** For the forward difference from even \(k\), fix \(x=sk^2\), put \(t=1/k\) and take \(\ell=0,2\). The degree-three expansions before restoring the charges are
\[
\begin{aligned}
 C_{k+\ell-1}+\eta_{k+\ell-1}
 &=1+At+[B+(1-\ell)A]t^2\\
 &\quad+[A_3+(3-2\ell)B+(1-\ell)^2 A]t^3+O(t^4),\\
 \gamma(xt(1+\ell t))
 &=1+\tfrac{x}2t+(\tfrac{\ell x}2+\tfrac{x^2}6)t^2
   +(\tfrac{\ell x^2}3+\tfrac{x^3}{24})t^3+O(t^4).
\end{aligned}
\]
In the product the \(\ell A x/2\) and \(-\ell A x/2\) terms cancel. Also \((1-\ell)^2\) agrees at the two shifts. Subtraction gives exactly \((x-2A)t^2+(2x^2/3-4B)t^3\). In this auxiliary expansion \(x\) stays fixed for the Cauchy estimate, including at the shifted argument. Indeed \(x\le8A<5000\). At \(|t|=10^{-4}=r_0\) the denominators are bounded below by \((1-10r_0)^j\), and \(|\gamma(z)|\le e^{|z|}\) by its integral formula. Each product costs below three. Thus the analytic remainder is bounded by
\[
 6t^4 r_0^{-4}/(1-2/(K_0r_0))<10^{17}t^4 .
\]
The two restored geometric terms and slit debits fit another \(10^{17}t^4\), even at the smallest \(t\). The published \(10^{18}t^4\) is conservative.

**271, lines 88–105.** Division by \(2sK_0t^2>0\) gives \(v(r+1)/2+2Ar^3/3-B/(Ar)+e\) for \(v=k-K_0\), \(r=k/K_0\). The checker verifies \(|e|<10^{-20}\), the absolute bounds 4000 and 7000 on the correction and its derivative, and \((10^8/2+7000\cdot10^4)/K_0+10^{-20}<10^{-18}\). For \(|v|>10^4\) even the coefficient \(3/4\) of \(|v|\) at the left edge dominates the correction. The forward difference excludes \(k<\kappa-10^{-18}\). For the upper exclusion \(k>\kappa+2+10^{-18}\), the preceding even index \(k-2\) is in the band, so its positive forward difference excludes \(k\). Both conclusions allow equality at the stated endpoints. The window has length below four and even spacing is two.

## 3. Sharpening 271 to one integer

Lines 108–115 accurately describe the precision used there. More precision is latent in the saved projections. Retain the analytic, residual and branch inputs of [Sections 708–709](../paper/Jets125.tex) and [the trajectory audit](Jets125.md). At weight \(r=2^{-24}\), charge the three errors **before** dividing by \(r^j\). The following common scaled radius works at every \(0\le j\le14\),
\[
 \tau=10^{-11}r^{14}<7.15\cdot10^{-113}.
\]
Indeed each scaled component costs at most
\[
 e^{68\pi}\!\left[
 \frac{10^{26}5000^{5/2}(5.5/\sqrt{5000})^{222}2^j}{1-2^{j-108.5}}
 +\frac{e^{-156\pi}}{1-e^{-144\pi}}
 +\frac{e^{-209\pi}}{1-e^{-228\pi}}
 +10^4(4\cdot10^{-220})+10^6\,2600^{3/2}10^{-225}
 \right]<\tau .
\]
The \(j\)-th power in the first term comes from the smaller weight on each pair of lengths. After multiplication by \(r^j\), the factor at the initial doubling is \(2^j\), and each further doubling contributes \(2^{j+5/2-111}\). The aliases and forcing are already bounded in the scaled norm. The independent comparison checks every \(j\). This avoids paying the order-14 loss on the zeroth and first harmonics. Serialized interval widths of the twelve projections and the chart are retained separately. The stationary position allowance is \(10^{-95}\) per scaled coefficient.

With \(h=-\log(1-\epsilon)\), \(H=h/\epsilon\), \(u=1/\epsilon-1/h\), let \(c\) be the first harmonic from the twelve height-68 samples weighted by \(e^{2\pi i j/12}\). Using the chart variables \(\sigma,Y\) of the amplitude calculation, form
\[
 J_{-D}=H\overline c\,e^{D(\sigma-u)}(e^{i\pi Y}+i\pi c)/2,
 \qquad J_D=-Hc\,e^{Du-i\pi Y}/2 .
\]
Conjugation here is coefficientwise. The checker uses a finite exponential of each nonconstant part and forms \(u\) with the extra slot of \(H\). Then \(h^*_{n,j}=-(-1)^j\Im[\epsilon^j]J_{-D}-(-1)^n\Im[\epsilon^j]J_D\) as in Section 560. Comparing the parity limits with Section 540 gives **exactly**
\[
 b=h^*_{\rm odd,0}/\pi,\quad
 K=(h^*_{\rm even,0}-h^*_{\rm odd,0})/(2\pi),\qquad
 A_j=D^j h^*_{\rm odd,j}/(\pi b).
\]
In particular \(b\) and \(A_j\) can use the same data. Reusing an independently rounded \(b\) would lose the integer. With \(A=A_1,B=A_2\), the result is
\[
 0.12179051 <\kappa-11292565130734167556778052681891166501<0.12179052 .
\]
There is exactly one even integer in the window of 271,
\[
 \boxed{k_* = 11292565130734167556778052681891166502}.
\]
The price excess \(B_s-1\) is \(1.02261845800677439178\ldots\cdot10^{-34}\). Direct differencing with common factorial numerators gives \(H(k_*-2)-H(k_*)>1.79916\cdot10^{-108}\) and \(H(k_*+2)-H(k_*)>1.40849\cdot10^{-108}\). Computing two independent price intervals and subtracting would lose those signs. This is a minimizer in the polynomial comparison, with no implication that the physical coefficients fail nearby.

## 4. Exact negative spectrum and nonattainment

All comparisons here have \(P_0=0\). These statements use only the original collar and the inputs of Theorem 265. The unmodeled physical spectrum is real by conjugate symmetry. Let \(h_\nu(v)=G_\nu(e^v-1)/b\) on \(0\le v\le s\). For **negative** integer frequencies the Taylor coefficient vanishes. Applying the same extraction to \(z^{j-1}P(z)\), using the same parity \(\nu=(-j-1)\bmod2\), gives
\[
 \widehat V(-j)=-\frac1s\int_0^s h_\nu(v)e^{-j(s-v)}\,dv,\qquad j\ge1 .
\]
In particular the whole negative spectrum is known up to the physical jump, independently of the unknown polynomial part. The minus sign and the exponent \(j\) follow before taking absolute values, since the slit factor \((1+u)^{j-1}du\) becomes \(e^{jv}dv\).

Define \(N^2=\sum_{j\ge250}|\widehat V(-j)|^2\). The full squared \(L^2\) distance to the trigonometric polynomials of degree at most 249 is \(\mathcal A(V)^2+N^2\). By nonnegativity the sums and integrals can be exchanged. Setting \(a=2s-u-v\) gives
\[
 N^2=s^{-2}\int_0^s\int_0^s
 \frac{e^{-250a}h_1(u)h_1(v)+e^{-251a}h_0(u)h_0(v)}
      {1-e^{-2a}}\,du\,dv.
\]
The sum of the two geometric kernels lies between \(e^{-502s}/a\) and \(e^{4s}/a\) for \(a>0\). Theorem 265 bounds \(h_\nu(v)\) between \(q_-v^{11}/(11b)\) and \(q_+e^{11s}v^{11}/(11b)\), where \(q_-=6.3262\cdot10^{28}\), \(q_+=6.3266\cdot10^{28}\). Thus
\[
 e^{-502s}s^{21} I(q_-/(11b))^2 \ \le N^2\le\
 e^{26s}s^{21} I(q_+/(11b))^2,\qquad
 I=\int_0^1\int_0^1\frac{u^{11}v^{11}}{2-u-v}\,du\,dv .
\]
The singular corner is integrable. In \(x=1-u,y=1-v\) split the square into two triangles, using \(y=tx\) on the first. Binomial expansion on each triangle gives
\[
 I=\sum_{i,j=0}^{11}(-1)^{i+j}\binom{11}i\binom{11}j
       \frac{L_i+L_j}{i+j+1},\qquad
 L_0=\log2,\quad L_i=1/i-L_{i-1}\ (i\ge1).
\]
Indeed \(L_i=\int_0^1 t^i/(1+t)\,dt\). The resulting bounds are
\[
 \boxed{1.7407\cdot10^{-1457}<N^2<1.7410\cdot10^{-1457}} .
\]
This controls one part of the actual angular trace. The positive frequencies carry the unresolved physical cost.

**Strictness at the price.** Choose \(a'\) strictly between \(R-1\) and \(\delta\). Extraction on the outer circle \(1+a'\) gives
\[
 d_{k-1}/k=J_k(a')+O((1+a')^{-k}).
\]
This remains true after any fixed polynomial change. Consequently, on either parity,
\[
 \widehat V(k)=\frac1s\int_s^{\log(1+a')} h_\nu(v)e^{-k(v-s)}\,dv
 -\frac{d_{k-1}}{ks}+O\big((R/(1+a'))^k/s\big)
 \sim \frac{h_\nu(s)}{ks}>0 .
\]
Here \(h_\nu\) uses the same formula up to \(\log(1+a')\). Integration by parts gives the leading term, and \(d_{k-1}=O(k^{-11})\). Thus infinitely many other positive modes are nonzero for any comparison failure. The infimum \(B_s\) is never attained. The sharp full squared distance for a failure has infimum \(B_s^2+N^2\), also unattained, since the negative spectrum is invariant under every allowed polynomial change. Both sharp thresholds may be used inclusively for exclusion of failures.

For the mean absolute value, equality at \(B_s\) is also safe. Equality of a Fourier coefficient with minus the mean absolute value would force the residual to be \(-e^{ik\theta}\) times a nonnegative real function almost everywhere. The reflected coefficients at \(k+j\) and \(k-j\) would be conjugate for every \(j\). This contradicts the opposite signs just proved for large \(j\), unchanged by any low polynomial. If only the infimum over low polynomials is bounded, that infimum is attained by finite dimensionality and coercivity. No claim about optimality of this last mean absolute threshold is needed.

## 5. A physical obstruction to the unmodeled projected tests

This part requires the **complete** 215-node, branch, replacement and normalization premises of Section 747. The short checker neither establishes nor presumes a new replay of those nodes. The older two pilot paths alone do not imply this part.

With \(m=n-2\), use the normalization of Sections 659 and 747
\[
 d_m=\frac{226\cdot227}{m(m-1)}X_{m+2}-C_m .
\]
The checker takes the intervals for the centers and the absolute fixed costs in [the recorded transform](../computations/samplecheck127.log), charges \(6.33\cdot10^{-1137}\) times the respective outward multipliers in both directions, and recomputes \(C_m\). The first three enclosures are

| \(m\) | lower endpoint exceeded | upper endpoint respected |
|---|---:|---:|
| 249 | .664222 | .664224 |
| 250 | .631412 | .631606 |
| 251 | .569451 | .631669 |

Their positive secant coefficients with \(P_0=0\) already have squared sum above \(1.1641\), exceeding \(B_s^2\). Even the three printed lower bounds \(28.54,28.28,27.98\) alone give more than \(1.14\) after the subtraction of \(C_m\) and the tiny slit charge. Thus the projection bound of Theorem 266 cannot hold without a model at the original starting frequency.

The same obstruction applies to **any** family in Theorem 268 using a common multiplier threshold \(\tau>0\) and the unmodeled projection budget \(\tau\) at every step. A test has to cover 250. If it is interior, then
\[
 g(kh)\ge (250/k)g(250h)\quad(k=250,251,252)
\]
because the numerator increases. If exterior, \(f(ks)\ge f(250s)>10^{-69}\), so the debit divided by \(f(250s)\) is less than \(10^{-600}\). In either case the squared cost of that test exceeds
\[
 \tau^2\sum_{m=249}^{251}
 \left(\frac{250}{m+1}\,d_m^{\rm lo}-10^{-600}\right)^2
 >1.15585\,\tau^2
\]
using the unrounded lower endpoints in the checker. This includes the dyadic family. It leaves the mean absolute value option open. It also leaves open budgets using the actual \(C_m\), a shifted starting order, or a model. For example the sum of the first three squared \(d_m-M_m\) for the geometric model of Section 757 is below .00107 under the same premises. The three-mode computation gives no estimate of all subsequent modes.

## 6. A unit-circle criterion using interior dilations

The aim is to retain the large early reserves \(C_m\), avoid the exterior secant at a step of size \(2^{-236}\), and reduce the unknown estimate to a single angular norm. For \(J=249\) retain the certified prefix through 250. For \(J=253\) the corresponding prerequisite is a prefix through 254. The following multiplier calculations apply to both indices independently of the verification status of those prefixes.

Set \(U(z)=zD_*(z)/b\) and \(F(z)=\sum_{m\ge J}d_mz^{m-J}\). Both have continuous unit traces by the coefficient decay. For a nonnegative measure \(\mu\) on \([0,1]\) of mass at most one write
\[
 Q_m=1-\int r^{m-J}\,d\mu(r),\qquad T_m=1-1/C_m .
\]
At \(m=J\) use \(r^0=1\) everywhere. Call \(\mu\) feasible if \(\int r^{m-J}d\mu(r)\le T_m\) for every \(m\ge J\), or equivalently \(C_mQ_m\ge1\).

**Criterion.** For any feasible measure it suffices for onset that
\[
 \left\|F(z)-\int F(rz)\,d\mu(r)\right\|_{L^2(|z|=1)}\le1
\]
with normalized arclength. Indeed the squared norm equals \(\sum_{m\ge J}Q_m^2d_m^2\). A failure would give one summand at least one. Infinitely many other summands are positive because \(Q_m>0\) and the physical jump forbids \(D_*\) being a polynomial. For strictly feasible measures even this last argument is unnecessary. With finitely many positive radii \(r_i\) and masses \(p_i\), the trace
\[
 U(z)-\sum_i p_i\,r_i^{-(J+1)}U(r_i z)
\]
has coefficients \(Q_m d_m\) at powers \(m+1\ge J+1\). Its mean absolute value after subtracting a trigonometric polynomial of degree at most \(J\) gives another criterion under strict feasibility. It suffices for the mean to be at most one. The unit-circle derivative and the two interior evaluations replace the tiny radial secant. Enclosing these evaluations remains a physical problem.

Feasibility is necessary for a universal unit projected bound in the polynomial comparison class with prefix fixed at \(J\). If \(Q_m C_m<1\), put \(d_m=-C_m\) and kill the other coefficients from \(J\) to a large cutoff by independent real monomials, preserving the actual jumps. The remaining tail tends to zero in squared norm because \(0\le Q_m\le1\) and \(d_m=O(m^{-11})\). This constructs a failing comparison of cost below one.

**A simpler one-node certificate.** At \(J=249\) take
\[
 q=T_{249},\qquad h=\log(q/T_{580})/331,\qquad \mu=q\,\delta_{e^{-h}} .
\]
For \(250\le m\le2500\) check the maximum of \(\log(q/T_m)/(m-249)\) at 580, the next largest at 581. The checker gives \(q=.95662522183077\ldots\), \(h=.0010519648552295\ldots\). For \(m\ge2500\), \(T_m>577/(m+577)\). At 2500 the exponential is already below this bound, and \(e^h>1+1/(2500+577)\) propagates it. Thus \(\mu\) is feasible and realizes the smallest \(Q_m\) simultaneously on \(249\le m\le580\). Indeed Hölder gives every feasible \(\nu\) the bound
\[
 \int r^{m-249}\,d\nu(r)\le T_{249}^{1-\theta}T_{580}^\theta,\qquad
 \theta=(m-249)/331 ,
\]
with the stated measure attaining it. The rounded \(q=.95662,h=.001052\) give strict feasibility, and the first three conditional squared debits together are below .002439.

## 7. The uniform minimax problem over all nonnegative dilations

The multiplier \(1/C_m\) would preserve exactly the budget for each index. To quantify the loss among feasible dilations define
\[
 A_J^{\rm opt}=\inf_{\mu\ {\rm feasible}}\ \sup_{m\ge J} C_m Q_m .
\]
Thus every feasible criterion costs at least the ideal weighted norm, and the ratio of its cost to the ideal cost is at most \(\sup_m C_mQ_m\). Single-frequency inputs show equality of this worst-case ratio. The following optimum ranges over arbitrary positive measures including continuous ones.

**Result.** For each \(J\) in the table the unique optimum consists of two interior atoms. The listed contacts are all the indices where \(C_m Q_m\) attains one or the upper optimum, in alternating order.

| \(J\) | contact indices \(m_0,m_1,m_2,m_3,m_4\) | lower bound on \(A_J^{\rm opt}\) | upper bound |
|---:|---|---:|---:|
| 249 | 249, 295, 605, 2344, 23483 | 1.10693428209741571201 | 1.10693428209741571202 |
| 253 | 253, 299, 607, 2264, 18387 | 1.09695098512839577790 | 1.09695098512839577791 |

**Existence and all-index check.** Put \(q=T_J\), \(n=m-J\), \(\mu=(q-p)\delta_{e^{-h}}+p\delta_{e^{-g}}\) with \(0<p<q<1,\ 0<g<h\). The value at \(m_0=J\) is one automatically. For \(i=1,\ldots,4\) set
\[
 f_i(p,h,g,A)=C_{m_i}\big(1-(q-p)e^{-hn_i}-pe^{-gn_i}\big)
  -\begin{cases}A&i\ {\rm odd},\\1&i\ {\rm even},\end{cases}
 \qquad n_i=m_i-J .
\]
The [checker](../computations/pricecheck128.py) fixes rational centers \(x\) explicitly in the two calls to `minimax`, and boxes \(X=x+[-10^{-22},10^{-22}]^4\). Writing \(z=e^{-hn_i},w=e^{-gn_i}\), each derivative row is
\[
 \big(C_{m_i}(z-w), C_{m_i}n_i(q-p)z,
 C_{m_i}n_i p w,\ -\mathbf1_{\{i\ {\rm odd}\}}\big).
\]
With \(M=f'(x)^{-1}\), interval computation gives \(\|Mf(x)\|_\infty<10^{-24}\) and \(\|I-Mf'(X)\|_\infty<10^{-14}\) in the induced norm. Thus \(y\mapsto y-Mf(y)\) maps the box into itself and contracts. Its fixed point is a root, with \(A\) in the stated interval. Every index from \(J\) through 27999 outside the five contacts satisfies \(1<C_mQ_m<A\) by directed interval checks on the whole box. At the contacts use the equations, avoiding a test for equality of rounded numbers.

For \(m\ge28000\), both parity bases without the geometric debit decrease along their parity and start below 1.03. For the lower inequality it suffices that
\[
 (m+577)\big((q-p)e^{-h(m-J)}+pe^{-g(m-J)}\big)<577 .
\]
This holds at 28000 and propagates because \(e^g>1+1/(28000+577)\). This proves all-index feasibility and the claimed contacts.

**Sharpness and uniqueness.** Set \(c_0=1\) and form the sparse real polynomial
\[
 H(r)=\sum_{i=0}^4(-1)^i c_i r^{n_i}.
\]
Solve the four linear equations \(H=rH'=0\) at \(e^{-h},e^{-g}\) for \(c_1,\ldots,c_4\). The interval linear system gives all four \(c_i>.0014\) in both cases. There are four sign changes, already exhausted by the two positive double roots by Descartes' rule. Since \(H(0)=1\), it is nonnegative on \([0,1]\) and vanishes only at those two points.

If any feasible \(\nu\) has objective \(W\), its even-contact moments are at most \(T_{m_i}\), and its odd-contact moments at least \(1-W/C_{m_i}\). Hence
\[
 0\le\int H\,d\nu
 \le \sum_{i\ {\rm even}}c_i T_{m_i}
     -\sum_{i\ {\rm odd}} c_i(1-W/C_{m_i}).
\]
For the constructed measure both inequalities are equalities. The right side is strictly increasing in \(W\), proving optimality. Equality forces support at the two roots and saturation of all five moments. The mass and the \(n_2\)-th moment determine both weights since the roots are distinct and positive. This proves uniqueness without assuming a finite support bound on the competitors.

**Rounded parameters for direct use.** Keep the formula \((q-p)\delta_{e^{-h}}+p\delta_{e^{-g}}\). All entries are exact decimals.

| \(J\) | \(q\) | \(p\) | \(h\) | \(g\) | strict upper bound on \(C_mQ_m\) |
|---:|---:|---:|---:|---:|---:|
| 249 | .95662522 | .06490856 | .001141172 | .00004218490 | 1.106935 |
| 253 | .953715089 | .0822085484 | .00117016494 | .00005373218 | 1.096952 |

Both masses decrease and both logarithmic steps increase from the exact optimum. Thus \(C_mQ_m>1\) at every index. The upper bounds use a direct repeat through 27999 and the same parity bounds beyond. At \(J=249\) the conditional cost of the first three frequencies is less than .00244 in squared norm. The shifted \(J=253\) test needs no contribution from those three or from \(m=252\), once the prefix through 254 is available. The central remaining task is an upper bound for the actual angular trace of Section 6. The minimax calculation isolates how little is lost by replacing a mode-dependent reciprocal by two positive interior evaluations.

## 8. Why the mean absolute test can evade the obstruction

The same first three readings that rule out the unmodeled projection are compatible with a mean absolute value below .665, even with the full physical jumps and every earlier coefficient fixed. There is a concrete weighted residual criterion for the actual secant. The extremal calculation also detects a strict effect of the tiny negative spectrum.

Retain the Section 5 premises. Write \(\alpha_i=\widehat V(250+i)\), \(i=0,1,2\), for the actual unmodeled secant. They lie in the three respective **open** intervals displayed there, as checked after the secant multiplier and slit debit. Let \(L\) be the infimum of
\[
 \|V_{\rm changed}-T\|_1
\]
over real polynomial changes to \(P\) divisible by \(z^{253}\), and trigonometric polynomials \(T\) of degree at most 249. Thus the first three high coefficients are fixed, with no failure constraint. Then
\[
 \boxed{\exp(-3\cdot10^{700})< L-\alpha_0 < \exp(-10^{689})}.
\]
The numerical exponents are convenient strict bounds. The cutoffs in this comparison are symbolic.

**A usable positive polynomial.** Set
\[
 a=\frac{\alpha_1}{.99(\alpha_0-.003)},\qquad
 c=\frac{\alpha_2}{.98(\alpha_0-.003)} .
\]
The interval checks give \(0<a<.965\) and \(2a^2-1<.863<.878<c<.975\). A probability on \([-1,1]\) with mean \(a\) and second moment \((1+c)/2\) is obtained by mixing \(\delta_a\) with the two endpoint masses \((1+a)/2,(1-a)/2\) at \(1,-1\), giving the endpoint distribution weight \((1+c-2a^2)/(2(1-a^2))\). Lift each \(x\) equally to \(\theta=\pm\arccos x\) to obtain an even probability \(\nu\) with real Fourier moments \(a,c\). For the normalized Fejér kernel
\[
 K_N(\theta)=N^{-1}\left|\sum_{j=0}^{N-1}e^{ij\theta}\right|^2
\]
define \(W=.003+(\alpha_0-.003)K_{100}*\nu\). This real polynomial has degree at most 99, is bounded below by .003 and has moments \(\alpha_0,\alpha_1,\alpha_2\) at frequencies 0, 1 and 2.

For **the actual secant**, subtract a polynomial \(T\) of degree at most 249 matching the low modes of \(V-e^{250i\theta}W\). Put \(E=e^{-250i\theta}(V-T)-W\). Then \(\int E=0\) in normalized measure. The pointwise inequality \(|W+E|\le W+\Re E+|E|^2/(2W)\) follows by squaring or the tangent inequality for the square root. Consequently
\[
 \int\frac{|E|^2}{W}\,\frac{d\theta}{2\pi}\le .67155
 \quad\Longrightarrow\quad
 \|V-T\|_1\le\alpha_0+.335775<1.
\]
This is a sufficient physical input with a known positive weight. It remains to prove the input. One can also vary the weight while keeping its mass and a positive lower bound.

**Upper comparison.** Put \(b_j=-\widehat V(-j)>0\) for \(j\ge250\). From Section 4,
\[
 b_j\le\frac{C}{j},\quad
 C=\frac{6.3266\cdot10^{28}e^{11s}s^{10}}{11b}<5\cdot10^{-693},
 \qquad
 b_j\ge \frac{\lambda}{j}\quad(j\ge 2/s),\quad
 \lambda=\frac{6.3262\cdot10^{28}(s/2)^{11}}{11\,b\,\exp(1)\,s}>7\cdot10^{-697}.
\]
For the lower bound integrate on \([s-1/j,s]\).

For \(H=\lfloor\exp(10^{689})\rfloor\), take
\[
 W_H=W-2\sum_{\ell=500}^H b_{\ell-250}\cos(\ell\theta).
\]
Its change from \(W\) is bounded by \(2C(1+\log H)<.0011\), so \(W_H>.001\). The shifted residual \(e^{-250i\theta}(V_{\rm changed}-T)\) can approximate in \(L^2\) the target
\[
 W_H+E_H,\qquad E_H=-\sum_{\ell>H} b_{\ell-250}e^{-i\ell\theta}.
\]
Indeed the frequencies \(\le-500\) are prescribed exactly, \(-499,\ldots,-1\) can be set by the low polynomial, and \(0,1,2\) are already correct. Each higher coefficient through an arbitrary finite cutoff can be set by its individual real monomial as in Theorem 270. All those target coefficients are real, and the untouched \(L^2\) tail tends to zero. This construction even has \(|d_{252}|<.665\) at cutoffs including the fourth reading, because the absolute third coefficient of \(W\) is at most its mean and \(\gamma\ge1\). The corresponding \(26<X_{254}<28\) fits the coarse fourth interval from Section 747. This compatibility concerns scalar enclosures only.

The pointwise inequality applied with \(W_H\) gives
\[
 L\le\alpha_0+500\|E_H\|_2^2
 \le\alpha_0+500 C^2/(H-250)<\alpha_0+\exp(-10^{689}).
\]
The same construction using only \(W\) and the original negative tail gives the simpler upper bound \(\alpha_0+N^2/.006\).

**Strict lower comparison.** Write \(Z=e^{-250i\theta}(V_{\rm changed}-T)\), \(A=\|Z\|_1\). Then \(\widehat Z(0)=\alpha_0\) and \(\widehat Z(-\ell)=-b_{\ell-250}\) for all \(\ell\ge500\). By Cauchy–Schwarz,
\[
 \||Z|-Z\|_1\le\sqrt{2A(A-\alpha_0)}=D
\]
using \(\big||Z|-Z\big|^2=2|Z|(|Z|-\Re Z)\). Nonnegativity of the Fejér mean of \(|Z|\) at zero implies
\[
 0\le 999A-2\sum_{\ell=500}^{M-1}(1-\ell/M)b_{\ell-250}+MD .
\]
Indeed the mean and the first 499 reflected pairs cost at most \(999A\), and the remaining error weights sum to less than \(M\). Take \(L_0=2/s+250\) and \(M=2\lceil L_0\exp(10^{700})\rceil\). The subtracted quantity is at least
\[
 \lambda\sum_{\ell=L_0}^{M/2}\frac1\ell
 \ge\lambda\log\!\left(\frac{M/2+1}{L_0}\right)>7000 .
\]
For \(A\le1\) this gives \(MD>6001\), hence \(A-\alpha_0>10^6/M^2\). If \(A>1\) the latter bound holds directly. The same uniform lower bound survives the infimum and exceeds \(\exp(-3\cdot10^{700})\). The folded negative spectrum therefore forces a positive slack even after optimizing the polynomial. Its size in this comparison is far too small to block the mean absolute test.
