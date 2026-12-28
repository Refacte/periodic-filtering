# Line review of Theorems 159–163 and 167, and a sharp short-slit bound

[Source](Stationary117.tex) · [Section 590](../paper/Slopes118.tex) · [Verifier](../computations/slopes118.py) · [Transcript](../computations/slopes118.log)

The six statements survive under the stated assumptions. In particular, the grid tests describe the unrestricted comparison classes in the statements. They supply no verified physical readings. The new Theorem 168 treats a shorter slit and gives a different budget with a sharp uniform constant. The proof and scope of its sharpness are in Parts 7–9.

Line ranges refer to Stationary117.tex with blank lines counted. The computational recheck uses Python with python-flint, assertions on. Run python -B slopes118.py in the [computations directory](../computations/README.md). The helper reads [multi115.log](../computations/multi115.log) and [endpoint111.log](../computations/endpoint111.log) for the analytic input intervals. It imports none of the earlier grid or optimization code. The analytic identification of the amplitudes and the FLINT backend are shared dependencies. The mathematical correspondence with Lean in Parts 1, 2 and 6 is checked by inspection of the types and arguments. The project build log separately verifies the formal files.

## 1. Theorem 159, lines 7–24

**7–18.** The tail is an element of the real inner product space \(E\), the head an arbitrary real-valued function on \(J\). No regularity, growth, summability or mutual independence of the head coordinates is required. The \(w_k\) need not be orthogonal and the two families of functionals can overlap completely. The equivalence is between a universal property of the *set* of compatible pairs and the joint inequalities in line 16. It would fail as a characterization of whether one fixed pair passes.

**20–21.** For each allowed \(z\), subtraction constructs the whole head. Cauchy–Schwarz bounds \(|\langle v,z\rangle|\) by \(B\|v\|\). If \(v\ne0\), \(z=tv/\|v\|^2\) realizes a given \(t\) of this size, since its norm is \(|t|/\|v\|\). For \(v=0\), necessarily \(t=0\). The smallest head value is attained at positive support and the smallest tail functional at negative support. Thus one violating endpoint suffices to refute a universal statement. Opposing rows \(v,-v\) need not attain their worst values together. The zero ball, zero functionals, empty types and incomplete inner product spaces cause no exception. At equality the strict test fails, the weak test passes.

[FreeHead117](../lean/FreeHead117.lean), lines 12–31, covers the bound and realization. Lines 32–54 use the agreement equations and prove existence, uniqueness and the full interval characterization. The head proof takes \(t=y_j-x_j\). Lines 55 onward use independent Boolean strictness choices and prove the universal equivalence. The quantifiers include every compatible tail and head. No precondition of joint endpoint attainment occurs.

**23–24.** In the total-budget example the row starts with 1 at \(\ell=0\). For every \(\ell>0\), \(225q^\ell/(225+226\ell)<1/(\ell+1)\). Hence its squared length is less than \(\sum_{i\ge1}i^{-2}<5/3\). The squared minimum cost exceeds \((27/20)^2(3/5)=1.0935\). The impossibility concerns the total budget. The same reading with only a tail budget is always feasible.

## 2. Theorem 160 and the tail-budget application, lines 29–56

**29–43.** The sign in a row is a single prescribed number \(\delta_j=\pm1\), independent of the tail index. For each allowed \(z\), absolute summability follows by bounding \(|w_{ja}\delta_j z_a|\le w_{ja} e_a\). This is valid even for an arbitrary index set in the unordered sense. The envelope need not be summable before weighting. A condition on a conditionally convergent signed sum would not suffice.

**45–46.** The sign that minimizes head \(j\) is \(z_a=\delta_j e_a\), since the observed tail sum is subtracted. The tail test is independently minimized by \(z_a=-e_a\). A zero envelope coordinate tests strict positivity of \(d_a\) itself. Both constructions are feasible because the remaining head values are free. Zero rows impose exactly the observed inequalities. The preceding argument uses no exchange of an infimum with an infinite intersection.

[Envelope117](../lean/Envelope117.lean), lines 10–25, proves domination and summability on the real line. Lines 26–43 implement the sign as a Boolean flip, prove its norm identity and involutivity, and solve the head equations. The existence theorem for the formally totalized sum is used together with actual summability from the domination lemma. Lines 44 onward prove both directions, using the specific adversaries above. A universal pass in these hypotheses is never vacuous.

**48–56.** Use [Energy116](../paper/Energy116.tex), lines 132–138, with \(u_a=a h_a\). A retained alias row has tail entries \(j q^\ell/(j+\ell N)\), \(\ell\ge1\), so its norm is \(\eta_j\). Its range in the radius-\(B\) tail ball is exactly \([-B\eta_j,B\eta_j]\). A single tail coordinate has range \([-B,B]\), including those that alias into a retained head. Any choice can be compensated by refitting all heads, then matching discarded bins by one low polynomial coefficient per bin. Thus any \(T_a\le B\) in the tail permits a failed strict sign for *every* reading. Otherwise head \(j\) can fail at infimal measurement size \(r^j[T_j-B\eta_j]_+/j\). At a positive minimum the weak row 225 needs strict overshoot to fail. A later minimizing row fails on equality. At a zero infimum the strict versus weak boundary must be tested separately, as the text does by limiting its equality convention to positive minima. Nothing here assumes a free head is bounded by \(B\).

## 3. Theorem 161, lines 61–82

**61–70 and 79–80.** For a total budget write \(D_j(q)=\eta_j\sqrt{B^2-T_j^2}\). For the tail budget use \(D_j(q)=B\eta_j\). All retained heads satisfy \(T_j<B\) at the stated numerical budget. The first invisible threshold exceeds \(B\), and the direct scan through 2300 followed by the strict cubic bound proves all later thresholds do too. The unclipped row is \(q^{j/N}(T_j-D_j)/j\), whose derivative has the sign of
\[
 (j/N)(T_j-D_j)-qD_j'.
\]
The ratio \(qD_j'/D_j\) is a weighted mean of \(\ell\ge1\) with weights proportional to \(q^{2\ell}/(j+\ell N)^2\). Its lower bound is 1. Its upper bound \(1/(1-q^2)\) follows by negative covariance under the unweighted geometric distribution, or by taking two independent copies and multiplying differences. This sharper inequality in [Optimal117](Optimal117.md) justifies [optimal117.py](../computations/optimal117.py), lines 107–132. The weaker \(1/(1-q^2)^2\) from Section 574 also passes in the new verifier. The low row decreases after the left endpoint until clipped to zero, and the high row increases up to the right endpoint. The other rows are bounded below on the bracket by combining the left prefactor with the right debit. The crossings and the two exterior obstructions establish global uniqueness. At the optimum the closed symmetric box fails because row 2047 also binds.

**Arithmetic audit.** In optimal117.py, lines 15–49, the alternating arctangent truncations have opposite signs at the two endpoints in Machin's identity. The parity signs in the numerator are \((-1)^{j+1}\) for the left amplitude of order \(j\) and \((-1)^{a+1}\) for the right one. The sorted endpoints and positive numerator allow ordinary division by the reversed bounds of \(b\). Lines 50–79 propagate the geometric coefficient before division by \(n^{3/2}\). The sign reversal at 225 exchanges endpoints. Lines 80–106 use eleven nested square roots for the radial factor and seven signed-positive squared alias terms followed by the first omitted denominator. The integer square root divides out one factor of the scale after the squared quantities are multiplied. The new slopes118.py, lines 18–85, redoes the calculation using nested reciprocal terms in the ten-term correction, a direct factorial evaluation of the geometric coefficient, and 13 aliases with the next denominator in the remainder. It confirms both bracket reversals, the printed tolerances, and the lower bounds 4.3996178 and 4.3715649 on all nonbinding rows.

**70–77 and 82.** For the asymptotic statement put \(C=N^2q\). The strict bound \(T_a>a^3/D\) ensures safety even when \(\gamma=1\). The debit on the scale of the measured row is between
\[
 \frac{r^jBq}{N+j}
 \quad\text{and}\quad \frac{r^jBq}{(N+j)\sqrt{1-q^2}} .
\]
For \(C\) in a positive compact interval it is \(\gamma C/D+O(\log N/N)\) at a fixed row and \(O(1/N)\) for \(x=j/N\ge1/2\). If \(j\to\infty\), \(x\le1/2\), the lower bound \(r^j j^2/D\) diverges because \(\log j-x\log N=(1-x)\log j+x\log x\). For the remaining bounded low indices the gap above 225 is strict. On \([1/2,1]\), \(x^2 C^x N^{2(1-x)}/D\) has logarithmic derivative \(2/x+\log C-2\log N<0\) eventually. It therefore has endpoint minimum \(C/D\). The odd one of \(N-2,N-1\) achieves this to \(O(\log N/N)\). Odd parity removes the small fixed even excess. Unlike in the total budget formula, there is no requirement \(T_j\le B\) on a competing head.

As \(C\to0\) the same odd row bounds the maximum possible tolerance by a quantity tending to zero, by first comparing to any small fixed \(C\). If \(C\to\infty\), the alias at 225 alone eventually exceeds its threshold uniformly since \(\gamma\ge\gamma_0>0\). Thus a positive maximum exists in the interior for all sufficiently large \(N\), and maximizers stay in a fixed compact range of \(C\). The two limiting affine pieces meet at \(DS_0/(1+\gamma)\). Their absolute slopes are bounded below by \(\gamma_0/D\), so twice the uniform function error divided by this bound controls displacement of any maximizer. This gives both estimates of the statement. The argument asserts uniqueness at the specified finite budget only.

## 4. Theorem 162, lines 87–109

**87–100.** Here \(e_a\) is a signed error. For the application of Theorem 160 the nonnegative envelope is \(t(N/a)^p\). The conclusion quantifies over *all* amplitudes below \(t_*\) with only the signed tolerance imposed on the readings. For a fixed smaller amplitude the optimal exponent need not be the same. In particular \(t=0\) is independent of \(p\). The row weights are absolutely summable against each fixed real power because \(q<1\).

**102–107.** For \(a\ge225\) set \(u_0(a)=1+2K(1-(a\bmod2))/b\), \(J_a=U(a)-u_0(a)\), \(s(a)=(a+1)(a+2)/D\). Then \(h_a=s(a)e_a+\Gamma_a\), \(m_j=T_j/j\). Writing \(a=j+\ell N\), \(F_a=q^\ell s(a)\) for fixed \(j\), the actual measurement is
\[
 r^{-j}d_j(H)=h_j+G_j+\sum_{\ell\ge1} F_a e_a .
\]
Here \(G_j\) always denotes the geometric *alias sum* of Section 581. Thus the adverse reading bound on \(\sigma_j h_j\) is \(4.34r^{-j}-\sigma_jG_j+t A_j(p)\). The sign of the geometric debit reverses in later rows. The strict inequality \(t<t_*\) leaves slack even at the critical exponent.

For either parity branch, differentiate each falling denominator of the reciprocal terms of \(U\). The smallest factor is \(a-7\), hence \(a|U'(a)|\) is bounded by \(N/(N-7)\) times the sum of the corrections at \(N\) in that branch weighted by their orders. Each bound is below \(1/2\). Thus \((a/N)^p U(a)\) increases on each branch for \(p\ge1\). The odd first point passes by \((N+1)U(N+1)>N U(N)\). This yields strict positivity \(U(a)+e_a>0\) throughout the tail. The retained allowances increase strictly with \(p\), by positive summands and \(a>N\) on aliases. Continuity follows by geometric domination on compact exponent ranges. A unique 225 crossing occurs in the asserted interval. The other rows pass already at 3.

**109.** If \(p<p_*\), choose \(t<t_*\) sufficiently close, then keep finitely many adverse aliases in row 225. Use negative errors so the fitted head increases. The finite fit \(d_{225}=4.34\) yields \(h_{225}>m_{225}\) and thus a strictly positive signed coefficient at 229, a failure. At \(t=t_*\) one isolated error \(-U(N)\) hides a zero at 2052. For a constant bound of 1 every tail sign holds strictly, although \(U(a)\downarrow1\) along odd indices. Any larger constant allows a hidden zero at a sufficiently large odd \(a=\ell N+1\). These counterexamples require freedom to refit the retained heads.

[tail117.py](../computations/tail117.py), lines 110–137, takes twelve aliases with a monotonically dominated geometric remainder for \(p\ge2\), and uses the differentiated geometric sum at \(p=0\). The recheck in slopes118.py, lines 86–99, sums sixteen terms for both cases. The remainder is bounded by \(F_{j+17N}/(1-.05)\) since from the seventeenth term even the ratio of the cubically weighted terms is at most \(q(1+1/17)^3<.05\). It reproduces the two endpoint signs and strict margins for all later rows and the constant bound at 3.81. The known \(\Gamma_N\) is below \(10^{-40}\). Its successive ratio is at most \(98/(a+1)<1/20\) by direct cancellation, giving \(|G_j|<10^{-35}\) with room.

## 5. Theorem 163, lines 114–143

**114–131.** In [Section 541](../paper/Revised113.tex), \(f(x)=B_\epsilon(Ax)\) with \(A=2\pi^2\), \(a_k=[x^k]f=A^k B_{k+1}/k!\), and \(g=f+K\log(1-x)-L\log(1+x)\). Take \(k=a+3\), \(n=k+1\). Multiplication by \((-1)^{k+1}k/b\) gives exactly \(w_nx_n/b\) and turns the leading model into \(u_0(a)\). Missing the factor \(k\) would invalidate the test. The cut error uses \(\int_0^\infty u(1+u)^{-k-1}du=1/(k(k-1))\). On the outer integral Cauchy–Schwarz applies to the normalized trace after subtracting any polynomial of degree at most 2050, since the least targeted Fourier index is 2051. This assumes the full-slit continuation and control at the outer joins. Pointwise values at the branch points alone do not provide the bound.

**132–141.** The geometric ratio of \((a+3)\rho^{-a-3}\) is less than one on the stated ranges. Each \(D_N<1\), so all tail signs are strictly positive. The adversarial upper row has errors \(D_a+J_a\), and the positive geometric alias helps. Since \(N\) is even, all indices in a row have the same parity and \(J_a\) decreases. Separating the first alias gives the published bound. For the lower rows one may charge \(D_a-J_a\le D_a-577/(a+2)\) and the geometric alias. The latter majorant before the geometric charge is positive and decreasing. The independent calculation in slopes118.py, lines 100–107, retains the actual \(J_a\) and \(D_a\) through the sixteenth alias rather than bounding by the first one or two, and charges twice the common alias remainder. This also verifies all three collars. The 1.00155 comparison on line 143 uses different eleven-term contour data and a different polynomial cutoff. It is not needed for the first-slope implication.

## 6. Theorem 167, lines 271–292

**271–290.** Every \(N>225\) is an integer. The sequence is already signed. Its first permanently positive index is 230 exactly when \(X_{229}\le0\) and \(X_n>0\) for all \(n\ge230\). A zero at 229 is allowed, while a zero at 230 fails. At \(N=226\) the strict head set is empty and 230 belongs to the tail. At larger \(N\), the final head index \(N-1\) gives \(n=N+3\) and the first tail gives \(n=N+4\). The values for \(n<229\) cannot affect this equivalence. Theorem 160 applies directly.

[Assembly117](../lean/Assembly117.lean), lines 7–16, encodes the two index subtypes and the sequence. Truncated subtraction for \(n<4\) yields 0, outside both types. Lines 17–49 invoke the least-index test in [Onset115](../lean/Onset115.lean), lines 66–88. The split into the weak 225 case and the strict cases, including the interval with no strict heads, agrees with the mathematics. The last theorem uses the actual universal quantifier over completions and applies the exact signed comparison. The formal statements cover the abstract indexed comparison. The Fourier map remains a separate argument.

**292.** To avoid clashes between the signed error and the envelope, write \(\bar e_a\) for the nonnegative bound. A full substitution into the abstract theorem is
\[
 x_j^{\rm head}=-\sigma_j h_j,\quad y_j=-\sigma_j(r^{-j}d_j(H)-G_j),
 \quad \delta_j=-\sigma_j,\quad z_a=e_a,\quad d_a^{\rm tail}=U(a).
\]
Set the row weights to \(F_a\) on matching aliases and zero off them. At 225 the assembled value is \(h_{225}-m_{225}\), at later retained indices it is \(h_j+m_j\), and in the tail it is \(U(a)+e_a\). They equal \(s(j)w_{j+4}x_{j+4}/b\) in the head and \(w_{a+4}x_{a+4}/b\) in the tail. All scale factors are positive. This yields the correct sign equivalence and does not evaluate a single unknown observation.

## 7. Theorem 168, short-slit proof

[Section 590](../paper/Slopes118.tex) uses the grid \(N=2048\), \(q=r^N=.041\), the same signed tolerances \(\sigma_j d_j(H)\le4.34\) and the same comparison weights \(U,\Gamma\). The comparison functions \(f\) have real coefficients and satisfy the full slit hypotheses of Part 5 with leading log multipliers \(-K,L\). No condition on the higher log coefficients is needed for sufficiency. In particular the result also applies if those jets are fixed. The smaller comparison class with the physical recurrence is not used in either sharpness claim.

Set \(\rho=1+\delta\), \(t=\log\rho\), \(p=\delta(P_++P_-)/b\), \(c=E_0/(bt)\). Here \(E_0\) is the normalized outer \(L^2\) distance of \(g\) from polynomials of degree at most 2050. Assume \(p+c<\mathrm e=\exp(1)\). We will first work throughout \(0<\delta\le.0000485\) and use the indicated crossing for the final restriction.

**Splitting each coefficient.** Write \(\widehat g_k=(2\pi)^{-1}\int_0^{2\pi}g(\rho e^{i\theta})e^{-ik\theta}\,d\theta\). On the outer trace the indicated polynomial space spans exactly frequencies 0 through 2050. Bessel gives \(\sum_{k\ge2051}|\widehat g_k|^2\le E_0^2\). For \(a\ge N\), \(k=a+3\), the error
\[
 R_a=w_{a+4}x_{a+4}/b-u_0(a)=e_a+J_a
\]
is the sum of a slit term and the outer term \(c kt e^{-kt}\xi_a\), with \(\xi_a=(-1)^{k+1}\widehat g_k/E_0\) when \(E_0>0\), and zero otherwise. Thus \(\sum|\xi_a|^2\le1\). By the jump estimate the slit term is bounded by
\[
 \frac{P_++P_-}{b}\int_0^\delta\frac{k u}{(1+u)^{k+1}}\,du
 \le p\min\{k\delta/2,1/\mathrm e\}.
\]
Indeed the integrand is bounded by \(ku\) and has maximum \((1+1/k)^{-k-1}<1/\mathrm e\) at \(u=1/k\). The latter follows by integrating \(1/(1+x)\) on \([0,1/k]\). Crucially the slit length remains \(\delta\) in this estimate. Since \(x e^{-x}\le1/\mathrm e\) for \(x\ge0\), \(|R_a|\le(p+c)/\mathrm e<1\). This gives strict tail signs from \(u_0\ge1\). No lower bound on \(\rho-1\) is needed for monotonicity.

**Passing from a coefficient to a row.** For \(a=j+\ell N\) define \(F_a=q^\ell s(a)\), \(k=a+3\), and
\[
 X_j=\frac{\delta}2\sum_{\ell\ge1}F_a k,\quad
 Y_j^2=\sum_{\ell\ge1}(F_a k t e^{-kt})^2,\quad
 C_j=\sum_{\ell\ge1}F_a J_a .
\]
All sums converge by geometric decay. Cauchy–Schwarz before summing absolute outer errors gives
\[
 \left|\sum_{\ell\ge1} F_a R_a\right|\le pX_j+cY_j .
\]
The series \(F_a k\) has ratio at most \(q(1+1/\ell)^3\). Relative to its first term the sum is bounded by \(1+8q/(1-27q/8)<1.381\). By the first term in \(Y_j\),
\[
 \frac{X_j}{Y_j}\le \tfrac{1.381}2\frac{\delta}{t}\exp((j+N+3)t)
 \le \tfrac{1.381}2(1+.0000485)^{2N+3}<1.
\]
The last step uses \(t\ge\delta/(1+\delta)\). Thus the debit is strictly below \(\mathrm eY_j\), including when the entire budget is in the outer norm. Combining the exact correction and geometric alias signs as in Part 4 gives
\[
 \sigma_j h_j
 <4.34r^{-j}-\sigma_j(G_j-C_j)+\mathrm eY_j(t).
\]
It suffices that all
\[
 Q_j(\delta)=r^j\{m_j+\sigma_j(G_j-C_j)-\mathrm eY_j(t)\}
\]
are at least 4.34. This allows equality for all these tests because the budget is open.

## 8. The first crossing and its sharpness

**Monotonicity and numerical comparison.** Differentiating \(Y_j^2\) in \(t\) and dividing by \(2t>0\) gives
\[
 \sum_{\ell\ge1} (F_a k)^2(1-kt)e^{-2kt}.
\]
Termwise differentiation follows by geometric domination of the polynomially weighted summands on compact intervals. Through \(\ell=8\), \(kt<1\) uniformly. Write \(M=(2N+2)\log(1+.0000485)\). The first term alone is at least
\[
 [q s(N+225)(N+228)]^2(1-M)e^{-2M}.
\]
Any negative part is bounded in magnitude by \(\sum_{\ell\ge9}(F_a k)^2\), since \((y-1)e^{-2y}\le1\) for \(y>1\). The ratio of the unsquared terms from index 9 onward is below .06. Thus the negative part is at most
\[
 \left[\frac{q^9 s(10N-1)(10N+2)}{1-.06}\right]^2.
\]
The first bound exceeds the second by direct interval comparison. Therefore \(Y_j\) increases and every \(Q_j\) decreases strictly throughout this range.

In slopes118.py, lines 108 onward, the first sixteen terms are used for \(C_j,Y_j^2\). The remainder in \(C_j\) is bounded by \(\sum_{\ell\ge17}F_a\) because \(0<J_a<1\) from the two parity starts and positivity of the ten reciprocal products. The error in \(\mathrm eY_j\) has the same bound by the triangle inequality and \(kt e^{-kt}\le1/\mathrm e\). The geometric bound in Part 4 covers both. The results are
\[
 \begin{split}
 4.34008593 &< Q_{2047}(.0000484)<4.34008595,\\
 4.33968042 &< Q_{2047}(.0000485)<4.33968044,\\
 Q_j(.0000485)&>4.3428693\qquad(225\le j<2047).
 \end{split}
\]
This proves existence and uniqueness of the crossing \(Q_{2047}(\delta_*)=4.34\) in the bracket and proves sufficiency on \(0<\delta\le\delta_*\). In particular \(\rho=1.000042,\ P_++P_-\le1000b,\ E_0\le500000\) meets the new bound. The uniform test requires both analytic inputs and the actual signed observations.

**Why the initial interval cannot be enlarged in this comparison class.** For \(\delta_*<\delta\le.0000485\) take \(f=f_{\rm lead}+g\), with
\[
 f_{\rm lead}=-K\log(1-x)+L\log(1+x),\qquad P_+=P_-=0.
\]
Choose \(j=2047\). Set \(E_0=cbt\) with \(0<c<\mathrm e\) close enough to \(\mathrm e\) that the strict inequality \(Q_j<4.34\) survives replacing \(\mathrm e\) by \(c\). Let \(Y_{j,m}\) be the norm through \(\ell=m\), and take \(m\) large enough that the strict inequality still survives this truncation. Choose the outer coefficients of the polynomial \(g\) at the corresponding frequencies by
\[
 [x^k]g=\rho^{-k}(-1)^{k+1} E_0
   \frac{F_a k t e^{-kt}}{Y_{j,m}},
 \qquad a=j+\ell N,\quad k=a+3,\quad 1\le\ell\le m.
\]
Set other degrees above 2050 to zero. These real coefficients give precisely the stated outer norm modulo the head polynomial. They yield \(\sum F_a R_a=cY_{j,m}\) in this row. Fit \(d_j(H)=-4.34\) and the other retained readings to zero. Each head coefficient is a nonconstant affine function of a distinct Taylor coefficient of \(g\) of degree at most 2050, so this is possible without changing the norm or the tail. Then
\[
 h_j=-4.34r^{-j}-cY_{j,m}+C_j-G_j<-m_j ,
\]
since \(\sigma_j=-1\). This defeats the sign at \(n=2051\). The resulting \(H\) is well defined at the interior grid even if it has polynomially growing coefficients. The comparison requires no full-circle derivative bound for \(H\). This proves sharpness of the largest *initial interval*, with no claim that all larger radii must fail, or that this witness has the physical higher log jets.

## 9. Why the constant \(\mathrm e\) is sharp

First consider the leading-only class. Pick arbitrarily large \(a=\ell N+1\) and let \(k=a+3\), so \(k\) is even. Take \(t=1/k\). For large \(k\), \(0<e^t-1<\delta_*\). The coefficient of \(f_{\rm lead}\) at \(k\) is \(-b/k\). Add \(b x^k/k\) to \(f_{\rm lead}\), giving a zero at \(n=k+1\). Its cost is \(E_0/(bt)=\rho^k=\mathrm e\), with both slopes zero. The hidden residue is 1. Refit the retained heads to zero readings by a polynomial of degree at most 2050. Thus even the closed bound with constant \(\mathrm e\) fails in this class.

Now prescribe any fixed real Taylor coefficients through order ten for each log multiplier, with leading terms \(-K,L\). Use the two Taylor polynomials \(\Lambda_+,\Lambda_-\) centered at \(+1,-1\) and set
\[
 f_0(x)=\Lambda_+(x)\log(1-x)+\Lambda_-(x)\log(1+x),
 \qquad g_0=f_0-f_{\rm lead}.
\]
Each other log is analytic near the opposite slit. The multipliers have a fixed derivative bound \(P=P_++P_-\) on all sufficiently short segments. Further polynomial additions do not alter them. Use the same sequence of even \(k\) and \(t=1/k\). Add \(-[x^k]f_0\) to the coefficient at degree \(k\). On the outer trace of the new remainder, the \(k\)-th Fourier coefficient is
\[
 \rho^k\{- [x^k]f_{\rm lead}+O(P\delta^2)\}
 =\mathrm e\{b/k+O(P/k^2)\}.
\]
Indeed the discrepancy between \(\rho^{-k}\widehat{(g_0)}_k\) and \([x^k]g_0\) is bounded by \(P\int_0^\delta u(1+u)^{-k-1}du\le P\delta^2/2\).

For \(m\ge1\), deform the integral of \(x^{m-1}g_0(x)\) inward. There is no origin residue. The normalized jump on either segment is bounded by \(P_\pm u\), so
\[
 |\widehat{(g_0)}_{-m}|
 \le P\rho^{-m}\int_0^\delta u(1+u)^{m-1}du
 \le P\delta\min\{\delta,1/m\}.
\]
Squaring and summing on each side of \(1/\delta\) yields a negative-frequency norm \(O(P\delta^{3/2})\). It is unchanged by adding a polynomial. The trace is square integrable and real-symmetric. All Fourier coefficients are real. At each fixed \(k\) add a finite real polynomial canceling enough other positive Fourier coefficients of degrees above 2050 to leave norm at most \(k^{-2}\) among those frequencies. Explicitly, subtract each selected coefficient times \((x/\rho)^m\) at its own index \(m\ne k\). This is possible by square summability, with no bound required on the degree. The target Taylor coefficient stays zero. After these high corrections, refit the retained grid rows by degrees 228 through 2050 as before. The finite changes preserve any prescribed initial Taylor coefficients through 227 and do not change either log multiplier.

By Parseval after removing the low polynomial, \(E_0=\mathrm e b/k+o(1/k)\), since \(P\) is fixed. Also \(P\delta/b\to0\). Thus for every larger proposed constant one can meet its strict budget on an arbitrarily short slit and still fail at \(k+1\). This sharpness concerns the uniform constant under finitely prescribed log jets, with the analytic remainder free. It neither constructs a solution of the physical recurrence nor addresses sharpness of \(\delta_*\) in that narrower class.
