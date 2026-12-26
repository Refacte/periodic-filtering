# Theorem 99 revisited and Theorem 102 on optimal truncation

Theorem 99 survives. A closed form for its averaging weights gives the sharp worst-case asymptotic, including the prefactor, for the choice of truncation depth in the weighted absolute series ball. This addresses the logarithmic coefficients. There is no implication of convergence for the regular series.

For reproducibility the line references count blank lines. T denotes Regular105.tex, S denotes Shape-review105.md, A denotes shape105.py, and Z denotes sharp106.py. The integer enclosure used here is the one in wiener105.py, explained in Wiener-review105.md. Run `python -B sharp106.py` alongside those programs using Python 3.12 and python-flint 0.9.0. The output is recorded in sharp106.log.

## 1. Line review of Theorem 99

**T 12–20, S 52–59.** The variable \(u\) is the transformed coordinate in the logarithmic coefficient problem. Thus the disk with weight \(\eta=(133/128)^2\) does not claim this radius in the physical mesh. For \(f=\mathcal D=\sum b_k u^k\) the verified weighted norm is \(<2.201\). Each absolute polynomial moment is finite. The smaller radius \(\eta_0=(201/200)^2\) with the separate error of \(3.2\cdot10^{-24}\) applies to the older degree-439 polynomial only. No estimate below mixes the radii.

**T 25–41.** Write \(U(x)=1-\sqrt{1-x}\), \(c_m=[x^m]U=\binom{2m}m/(4^m(2m-1))\), \(m\ge1\). The functional \(W_m(g)=-[x^m]g(U)/c_m\) kills constants. With
\[
 q_{m,k}=\frac{[x^m]U^k}{k c_m}
 =2^{k-1}\frac{\binom{2m-k-1}{m-k}}{\binom{2m-2}{m-1}}\quad(1\le k\le m),
\]
and \(q_{m,k}=0\) for \(k>m\), the row on the monomial \(-u^k\) is
\[
 F_{r,n}=W_{n-r}(f^{(2r)})=(k)_{2r+1}\,q_{n-r,k-2r}
 \quad(k\ge 2r+1).
\]
Here \((k)_j=k!/(k-j)!\) is the falling factorial. The row vanishes for \(k<2r+1\). Lagrange inversion applies to \(U=x/(2-U)\), giving the displayed binomial coefficient. The weight starts at 1 and the ratio at \(k<m\) equals \(2(m-k)/(2m-k-1)\le1\). The ratio at the first index is one when \(m>1\). The jump to zero after \(k=m\) must be taken separately. In particular all weights lie in \([0,1]\). For each fixed \(k\) they approach one as \(m\) grows. Domination by the absolute factorial moment gives the limit \(C_r=-f^{(2r+1)}(1)\).

**T 43–61, S 61–71.** With \(g(u)=f(u)+(1-u)f'(u)\) we have \(g'(u)=(1-u)f''(u)\). Thus \((g(U))'=f''(U)/2\). The other identity follows from \(2(1-x)U'=1-U\). Taking \([x^m]\) in \(g(U)=f(U)+2(1-x)(f(U))'\) gives
\[
 W_m(g)=(2m-1)(W_{m+1}(f)-W_m(f)).
\]
For \(m\ge2\) the derivative identity gives \(W_m(g)=W_{m-1}(f'')/(2m-3)\). Substitution at \(m=n-r\) yields precisely T 58–59. The lower endpoint \(m=1\) is excluded because \(W_0\) is undefined. At depth \(p=n-1\) the last step uses \(m\ge2\) and lands on the defined row \(W_1\) or higher.

**T 64–70, S 73–86.** Put
\[
 T_{p,n}=\left(2^p p!\prod_{i=1}^p(2n-2i-1)\right)^{-1},\qquad T_{0,n}=1.
\]
The ratio \(T_{p,n+1}/T_{p,n}=(2n-2p-1)/(2n-1)\) gives the correct telescoping difference in T 67–68. Every row at a fixed order is bounded. Every positive nested kernel has finite mass, as the explicit calculation in Part 3 also shows. Thus the rearrangements are absolutely convergent. The fixed-order limit of the normalized average follows since its support lies in \(m\ge n\). No uniform assertion about the limit of the rows at moving \(p\) is used.

**T 72–84, S 95–126.** The positive factorial moment bounds the last average. The factor \((2p+1)!\) in the binomial majorant reduces to \((2p+1)(2p-1)!!\) after division by \(2^p p!\). For the concave logarithm, the trapezoids on \([1/2,p+1/2]\) lie below the integral. Restoring half the left endpoint and removing half the right endpoint yields \(p\log(p+1/2)-p\). The strict second inequality follows from \(\log(1+x)<x\) for \(x>0\). For \(n\ge160p\), the smallest denominator \(2n-2p-1\) is at least \(318p-1\ge317p\), including equality at \(n=160,p=1\). The remaining two numerical inequalities are strict. With \(\delta=1305/16384\), \(317\delta^2>2\) and \(2.201\sqrt{\mathrm e}/\delta<46\). Part 5 improves this bound. The estimate at S 121–126 applies to a variable norm ball. The matching lower bound appears in Part 4.

**T 86–91, A 14–76.** The inherited program charges the full norm remainder once to each functional, by the maximum of \(k^{2r+1}\eta_0^{-k}\), which is valid since \(q_{m,k}\le1\). The same bound applies at the limiting derivative. Differentiation is applied to the center polynomial before substitution. Missing high powers of the polynomial composition cannot enter lower coefficients because \(U(0)=0\). The separate error covers the entire omitted series. The overlap tests in A 66–71 number \(4(550-2)=2192\). They are consistency tests, while the exact chain rule proves the identities. The aggregate moment check in A 36 is at \(\eta_0\). The larger radius for growing truncation is supplied by the separate integer series verification.

**T 94–103, A 77–98.** The eighth derivative of the degree-439 polynomial has degree at most 431. Its even terms after expansion around 1 have degree at most 215 in \(x\), hence no coefficient at \(m\ge550\). For odd powers the quotient \([x^m](1-x)^{j+1/2}/c_m\) starts at \(-1\) and changes by the factor \(-(2j+1)/(2m-2j-1)\). Taylor division gives the sign and \(T_{j,m}\) of T 97. Every positive majorant factor decreases in \(m\). A 90 uses the center's ninth derivative with the joint error already charged. One must avoid replacing this by an unrelated numerical estimate of \(C_4\) before bounding the polynomial tail. The actual check is valid. The direct tests end at \(n=554\) for the fourth row and the infinite calculation begins at that same index. The negative row forces \(F_{3,n}\) to decrease strictly to \(C_3\), giving a strict lower bound and a weak upper bound by \(F_{3,22}<-.80\).

**T 105–117, A 113–134.** The ratio \(T_{3,n}/T_{2,n}=1/(6(2n-7))\) gives \(R_{2,n}=C_2-R_{3,n}/(6(2n-7))\). For \(n\ge23\), \(C_3<R_{3,n}<-.80\) and \(1.827/(6\cdot39)<.00815\) imply \(R_{2,n}<0\). The same last argument would fail at 22. The test includes 22 explicitly. The bound \(-R_{3,n}>.80>15(2n-7)(-C_2)/n\) implies
\[
  0<-R_{2,n}<(-C_2)(1-5/(2n)).
\]
Since \(2n(2n-3)T_{2,n}=n/(4(2n-5))\), this gives the claimed upper constant \(-C_2/8\). The other scaled residual is exactly \(-R_{3,n}\). The two fixed-depth limits show that neither constant can be lowered. The strict failures at 11 rule out any smaller starting index for an uninterrupted tail. The review in Part 2 checks these numerical assertions again without the degree-439 approximation or the Taylor-at-one transfer.

## 2. Independent arithmetic check of the sharp inequalities

The input in Z 15–52 is the integer absolute-series solver of wiener105.py. This shares the analytic reduction and enclosure method for \(f\), and is independent of the earlier degree-439 input and shape test. Its central polynomial is \(P=\sum_{k=0}^{515}(B_k/D)u^k\), with \(D=2^{410}133^{1030}\), after reversing the change of variable by \(\eta^{-k}\). In this paragraph \(B_k\) denotes only the integers in the program. The returned absolute norm error is \(E\). All subsequent tests use exact integers and fractions.

For any odd derivative index \(j\) the allowance on either row or limit is
\[
 \epsilon_j=E(k_*)_j\eta^{-k_*},
 \qquad k_*=\left\lfloor\frac{j\eta}{\eta-1}\right\rfloor .
\]
The ratio of the quantity at \(k\) to that at \(k-1\) for \(k>j\) is \(k/((k-j)\eta)\). At an exact tie the formula uses the larger maximizing index. Z 54–112 computes the center limits and finite rows using the binomial formula for \(q\). For \(z_n\) it charges \(2\epsilon_1+T_{1,n}\epsilon_3\). The error of \(y_n=z_n-C_2T_{2,n}\) includes an additional \(T_{2,n}\epsilon_5\). The two comparisons charge the uncertainty of their right sides too. The finite conclusion includes both strict failures at \(n=11\) and the signs for \(12\le n\le22\). The transcript gives the following outward enclosures,
\[
 \begin{aligned}
 .001018902049920&\le -C_2/8 \le .001018902049922,\\
 1.82672715807400&\le -C_3 \le 1.82672715810972 .
 \end{aligned}
\]

Z 110–132 checks \(F_{3,22}<-.80\), \(F_{4,21}>0\) and the negative fourth row for \(22\le n\le257\) by direct rational calculations. For \(m=n-4=254+x,\ x\ge0\), put \(J=507\) and \(d_j=-(j+8)_9 B_{j+8}\). Start with \(P_J=d_J,Q_J=1\) and descend in \(j\) by
\[
 Q_j=(2m-j-1)Q_{j+1},\qquad
 P_j=2(m-j)P_{j+1}+d_jQ_j .
\]
For \(j\le506\) the smallest constant in a denominator is \(508-506-1=1\). Thus every coefficient of \(Q_1\) through degree 506 is strictly positive. At an integer \(m<J\), the zero numerator factor at \(j=m\) kills all terms beyond the support of \(q\), so the resulting \(P_1/(DQ_1)\) still equals the fourth center row. Each of the 507 coefficient ratios of \(-P_1\) to \(DQ_1\) exceeds \(104.595774+\epsilon_9\). This proves strict negativity including the infinite tail, independently of the shifted Taylor estimate. The sign argument of Part 1 now applies.

## 3. Theorem 102 — the exact norm and optimal depth

For \(\eta>1\) use the algebra of series \(f(u)=\sum b_k u^k\) with \(\|f\|_\eta=\sum |b_k|\eta^k<\infty\). Define
\[
 \mathcal E_{p,n}=\sup_{\|f\|_\eta\le1}
 \left|W_n(f)-\sum_{r=0}^{p-1}(-1)^r C_r(f)T_{r,n}\right|,
 \quad N=n-1,\quad 1\le p\le N,\quad d=2p+1.
\]
The optimization below is over the depth of this prescribed expansion chosen before \(f\). It makes no assertion of optimality over other estimators or a lower bound for the particular physical function.

**Theorem 102.** Write \(\delta=\eta-1\), \(k_*=\lfloor d\eta/\delta\rfloor\), and \(a_*=\delta^2/(1+\delta^2)\). Let \(M\) be the integer random variable supported on \(m\ge n\) with distribution function
\[
 \Pr(M\le m)=\prod_{i=1}^{p}\frac{2(m-n+i)}{2m-2i+1}.
 \tag{1}
\]
Then
\[
 \mathcal E_{p,n}
 =T_{p,n}\max_{d\le k\le k_*}
  (k)_d\eta^{-k}\,\mathbb E\,q_{M-p,k-2p}.
 \tag{2}
\]
For \(p/N=t\to a\in(0,1)\), put \(g(t)=t\log(t/\delta^2)+(1-t)\log(1-t)\). Then
\[
 \mathcal E_{p,n}\ \sim\
 \frac{\sqrt{\eta d/\pi}}{\delta\,\big(1+a/((1-a)\delta^2)\big)}
 \exp(Ng(t)).
 \tag{3}
\]
Consequently
\[
 \boxed{\displaystyle
 \min_{1\le p\le N}\mathcal E_{p,n}
  \ \sim\ \sqrt{\frac{\eta N}{2\pi(1+\delta^2)}}(1+\delta^2)^{-N}.}
 \tag{4}
\]
Taking \(p\) nearest to \(a_*N\) attains (4) asymptotically. Any asymptotically minimizing sequence has \(p-a_*N=o(\sqrt N)\). For the certified physical value \(\eta=17689/16384\), Part 5 gives two explicit finite bounds.

**Proof of (1)–(2).** Repeated summation of the exact difference rule of Theorem 99 gives the unnormalized weight of a path \(n\le m_1\le\cdots\le m_p\) as
\[
 \prod_{i=1}^p w_i(m_i),\qquad
 w_i(t)=\frac1{(2t-2i-1)(2t-2i+1)}.
\]
Its last row is \(F_{p,m_p}\). To sum over all paths with \(m_p\le m\), set
\[
 U_0(m)=1,\qquad
 U_j(m)=T_{j,n}\prod_{i=1}^j\frac{2(m-n+i)}{2m-2i+1}.
\]
For \(1\le j\le p\) set \(U_j(n-1)=0\). At \(m=n\) the formula gives \(U_j(n)=w_j(n)U_{j-1}(n)\). For \(m>n\),
\[
 \frac{U_j(m-1)}{U_j(m)}
 =\frac{(m-n)(2m-1)}{(m-n+j)(2m-2j-1)}.
\]
Subtracting from one gives numerator \(j(2n-2j-1)\) over the same denominator. Hence
\[
 U_j(m)-U_j(m-1)=w_j(m)U_{j-1}(m).
\]
This proves by induction that \(U_j\) is the cumulative unnormalized path mass. Its limit is \(T_{j,n}\). In particular (1) is a distribution function even though some individual factors in the product can exceed one. Normalizing and applying the monomial identity in Part 1 gives (2) first with the supremum over all \(k\ge d\). The upper estimate is the triangle inequality in the weighted absolute norm. Equality for a given \(k\) is obtained on \(-\eta^{-k}u^k\). The expectation is positive, at most one and nonincreasing in \(k\), even when the support jumps. The remaining factor \((k)_d\eta^{-k}\) is decreasing beyond \(k_*\) by its explicit ratio. This proves the finite maximum formula.

An alternative formula for the monomial error, valid also when \(k>n\), avoids summing the infinite expectation,
\[
 T_{p,n}(k)_d\,\mathbb E\,q_{M-p,k-2p}
 =(-1)^p\left(kq_{n,k}-\sum_{r<p}(-1)^r(k)_{2r+1}T_{r,n}\right).
 \tag{5}
\]
Z 135–180 compares (1) with 2,451 exact nested masses and tests the damping and finite maximum rule with 4,624 rational examples. These are ancillary checks of identities proved above.

## 4. Large-order proof and the optimal prefactor

**Limit of the damping.** Suppose \(p/N\to a\in(0,1)\) and \(k/N\to 2a\eta/\delta\). On any compact subinterval of \(x>0\), take \(m=\lfloor xN^2\rfloor\). In the logarithm of (1) the first-order sum is
\[
 \sum_{i=1}^p\frac{-(n-i)+(i-1/2)}m=-\frac{p(n-p-1/2)}m .
\]
The error is \(O(pn^2/m^2)=O(1/N)\), uniformly on the chosen interval. Hence \(M/N^2\) converges in law to \(X>0\) with distribution \(\exp(-a(1-a)/x)\). For \(s=m-p\) and \(\ell=k-2p\), eventually \(1\le\ell\le s\) on this interval. Expanding the product of the successive ratios for \(q\) gives
\[
 \log q_{s,\ell}
 =\sum_{j<\ell,\ j\ge1}\log\left(1-\frac{j-1}{2s-j-1}\right)
 =-\frac{(\ell-1)(\ell-2)}{4s}+O(\ell^3/s^2).
\]
This converges uniformly to \(-a^2/(\delta^2 x)\). The weights are bounded by one, and the limiting distribution has arbitrarily little mass outside large compact subintervals of \((0,\infty)\). Integration therefore yields
\[
  \mathbb E\,q_{M-p,k-2p}\longrightarrow
  \mathbb E\,e^{-a^2/(\delta^2 X)}
  =\frac1{1+a/((1-a)\delta^2)}.
 \tag{6}
\]
The last equality uses the exponential law of \(1/X\) of rate \(a(1-a)\).

**Location of the maximum.** Set \(z=\delta/\eta\in(0,1)\) and
\[
 P_d(k)=\binom{k}{d} z^d(1-z)^{k-d}.
\]
Then \((k)_d\eta^{-k}=d!\delta^{-d}P_d(k)\). The maximum of \(P_d\) occurs at \(k_*=\lfloor d/z\rfloor\), including the larger of any tied pair. Stirling's formula gives
\[
 P_d(k_*)\sim\frac{\sqrt{\eta}}{\sqrt{2\pi d}}
 \qquad(d\to\infty).
\]
Indeed the exponent in the binomial probability, apart from the Stirling prefactor, is \(-k_*D(d/k_*\Vert z)\) where \(D(u\Vert z)=u\log(u/z)+(1-u)\log((1-u)/(1-z))\). It is \(O(1/d)\) in magnitude by Taylor's theorem. For any fixed \(b>0\), \(d\le k\le k_*-bN\) forces \(d/k\) to stay a positive distance from \(z\) in the interior scaling. The bound \(P_d(k)\le e^{-kD(d/k\Vert z)}\) follows by comparing with the binomial probability at parameter \(d/k\), with the usual continuous interpretation at \(d=k\). This bound decays exponentially in \(N\). At \(k_*\) the damping in (6) has a strictly positive limit. Therefore every maximizing \(k\) has \(k/N\to2a\eta/\delta\). The product at such a maximum is squeezed between its value at \(k_*\) and \(P_d(k_*)\) times the damping at that maximum. By (6) these have the same asymptotic. In particular using \(k_*\) is asymptotically optimal even when it is not the exact maximizing index.

**Asymptotic norm.** Write \(H_j=\prod_{i=1}^j(i-1/2)\), \(H_0=1\). Then
\[
  T_{p,n}d!=d\,\frac{H_p H_{N-p}}{H_N},
 \qquad H_j=\frac{(2j)!}{4^j j!}\sim\sqrt2\,(j/\mathrm e)^j .
\]
Substituting this and the preceding maximum into (2) proves (3). The actual ratio \(t=p/N\) must be retained in the exponent. Substituting the limiting \(a\) there need not give the correct prefactor.

**Exclusion of the two endpoints.** A uniform polynomial lower bound on the damping at \(k_*\) suffices, even when \(p/N\to0\) or 1. Set \(\ell=k_*-2p\), \(m_0=n+2\ell^2\). For \(m\ge m_0\), \(s=m-p\ge 2\ell^2\). Each factor loss in \(q_{s,\ell}\) is at most \((j-1)/s\). Their sum is at most \((\ell-1)(\ell-2)/(2s)\le1/4\), so \(q_{s,\ell}\ge3/4\). Given the initial \(p-1\) path coordinates with last value \(v\) (take \(v=n\) for \(p=1\)), the conditional distribution of the final coordinate is proportional to \(w_p(m)\) on \(m\ge v\). Its mass above or at \(m_0\) is one if \(v\ge m_0\), and otherwise it equals
\[
 \frac{2v-2p-1}{2m_0-2p-1}\ \ge\ \frac1{2m_0-2p-1}.
\]
Since \(k_*\le (2N+1)\eta/\delta\), this gives a lower bound \(c_\eta N^{-2}\) on the damping, uniformly for all \(1\le p\le N\). Also \(P_d(k_*)\) lies between \(c'_\eta/\sqrt d\) and 1 by the asymptotic and positivity at the finitely many remaining \(d\). Using bounded positive upper and lower constants for \(H_j/(j/\mathrm e)^j\) including \(j=0\), we obtain uniformly
\[
 \log \mathcal E_{p,n}=N g(p/N)+O_\eta(\log(N+1)).
\]
Here \(0\log0=0\). The strictly convex rate \(g\) has the unique minimizer \(a_*=\delta^2/(1+\delta^2)\) and minimum \(-\log(1+\delta^2)\). Thus minimizing sequences must approach this interior ratio. In (6) the limiting factor at \(a_*\) is exactly \(1/2\). A nearest integer to \(a_*N\) incurs only \(O_\eta(1/N)\) in the exponent above the minimum. Applying (3) to that depth and to any minimizing sequence gives (4). The strict positive second derivative near \(a_*\) shows that a ratio of the error to the minimum tending to one requires \(p-a_*N=o(\sqrt N)\). The converse follows from (3) as well. This completes the proof.

## 5. Explicit finite bounds for the physical coefficient problem

For \(\eta=17689/16384\), \(\delta=1305/16384\), and \(\|f\|_\eta<2.201\), the following estimates require no large-order approximation. Let \(d=2p+1\). At \(k=k_*\) we have \(k\ge13d\). The elementary Stirling ratio \(b_j=j!/(\sqrt j(j/\mathrm e)^j)\) decreases to \(\sqrt{2\pi}\) for \(j\ge1\), since \(\log(1+1/j)=\int_j^{j+1} dx/x\ge 1/(j+1/2)\). The binomial exponential factor is at most one. Hence
\[
 P_d(k_*)\le\sqrt{\frac{k_*}{2\pi d(k_*-d)}}\le\sqrt{\frac{13}{24\pi d}} .
\]
The ratio \(H_j/(j/\mathrm e)^j\) increases to \(\sqrt2\). Indeed its logarithmic increment is \(\log(j-1/2)-\int_{j-1}^j\log x\,dx\ge0\) by concavity, including the first interval by a limit. Its value at zero is 1. Thus
\[
 \frac{H_pH_{N-p}}{H_N}\le\sqrt2\,(p/N)^p(1-p/N)^{N-p}.
\]
Using only the upper bound one on the damping in (2) now gives
\[
 \left|V_n-\sum_{r<p}(-1)^r C_rT_{r,n}\right|
 <16.24\sqrt{2p+1}\,e^{N g(p/N)}
\]
because \((2.201/\delta)\sqrt{13/(12\pi)}<16.24\).

For the original choice \(p=\lfloor n/160\rfloor\), \(n\ge160\), one can instead use \(H_p\le\sqrt2(p/\mathrm e)^p\) and each denominator half-factor at least \(317p/2\). Therefore the error is less than
\[
 16.3\sqrt{2p+1}\,e^{-p},
\]
since \(317\delta^2>2\). For the alternative choice \(p\) nearest to \(a_*N\), \(N=n-1\ge159\), one has \(1\le p\le N\) and
\[
 N(g(p/N)-g(a_*))=N D(p/N\Vert a_*)\le\frac1{4Na_*(1-a_*)}<.252 .
\]
Use \(\log u\le u-1\) for the first inequality. The positive exponential series gives \(e^{.252}\le1+.252+.252^2/(2(1-.252/3))<1.287\). The error is consequently less than
\[
 21\sqrt{2p+1}\,(1+\delta^2)^{-N}.
\]
The strict comparisons are checked in Z 140–150 with rational arithmetic and \(\pi>3.14\). These bounds presume exact derivatives in the retained sum. They do not price the conditioning or work required to evaluate the high derivatives.
