# Theorem 98 and sharp errors from the square-root substitution

**Verdict.** I found no invalidating step in Theorem 98 under the hypotheses of Theorems 96 and 97. A separate coefficient calculation, using the same absolute-series enclosure as input, proves the old conclusions without the half-line polynomial argument. It also gives optimal constants for two successive errors. Both new estimates start at \(n=12\) and fail at \(n=11\).

The reference letters below mean [T, the manuscript](../paper/Alternation104.tex), [S, the full proof](Signs104.md), [P, the original interval program](../computations/signs104.py), [R, the second run](../computations/reverse104.py), and [A, the new calculation](../computations/shape105.py). Line numbers include blank lines. The new [transcript](../computations/shape105.log) uses Python 3.12 and python-flint 0.9.0. Run from the package root with the command

    python -B shape105.py

## 1. Adversarial audit of the earlier proof

**T 119–141 and 235–245, S 124–135.** Put \(U(x)=1-\sqrt{1-x}\), \(c_n=[x^n]U=\binom{2n}{n}/(4^n(2n-1))\) for \(n\ge1\), \(f=\mathcal D\), and \(f(u)=\sum b_k u^k\). The variable \(x=Z/R\) has \(Z=-\epsilon\), so
\[
 V_n=\frac{R^n(-1)^n A_n}{c_n}=-\frac{[x^n]f(U(x))}{c_n}.
\]
The leading minus is necessary. Lagrange inversion of \(U=x/(2-U)\) gives
\[
 q_{n,k}=\frac{[x^n]U^k}{k c_n}
   =2^{k-1}\frac{\binom{2n-k-1}{n-k}}{\binom{2n-2}{n-1}}\quad(1\le k\le n),
\]
and \(q_{n,k}=0\) above that range. Thus \(q_{n,1}=1\) and the next-to-current ratio is \(2(n-k)/(2n-k-1)\) only for \(1\le k<n\). It is 1 at \(k=1<n\), with strict decrease for \(1<k<n\). There is no \(0/0\) test at \(n=1\). The last weight falls from \(q_{n,n}>0\) to zero. The prefix formula and coefficientwise limit to \(S=-f'(1)\) follow. The weighted norm with \(\eta>1\) implies absolute convergence of all polynomial moments. The moment allowance for degree \(p\) in S 133 follows by retaining the \(p\)-th term in \((1+(\eta-1))^{k+p}\). In particular the derivative moments used in T 240 exist.

**T 247–261, S 139–149.** With \(3\le k\le n\), dividing the displayed binomial quotients gives
\[
 \frac{q_{n+1,k}}{q_{n,k}}=\frac{(2n-k)(2n-k+1)}{2(n-k+1)(2n-1)},
 \qquad
 \frac{q_{n-1,k-2}}{q_{n,k}}=\frac{2n-3}{2(n-k+1)}.
\]
Subtracting one in the first quotient leaves numerator \(k^2-3k+2\). At \(k=n+1\) one must instead divide the last nonzero weights in rows \(n+1\) and \(n-1\), obtaining \(n(n-1)/((2n-3)(2n-1))\). At \(k=1,2\) the difference is zero for \(n\ge2\). This includes the exceptional case \(n=2\), where only the endpoint remains. Multiplication by \(-k b_k\) and reindexing \(j=k-2\) give the stated \(D_n\). Its limit is \(D=-f'''(1)\). Section 2 below gives an independent derivation that avoids this endpoint split.

**T 262–266, S 150, P 243–275, R 41–72.** At weight \(\eta=\lambda^2\), P 245 takes the coefficient of \(t^{2k}\) and divides by \(\eta^k\), rather than by \(\lambda^k\). P 246 allows the entire norm remainder divided by \(\eta^k\) on each retained coefficient. The recurrence starts at \(q_{m,1}=1\) and updates only when \(j<m\). The arrays v and d include an unused zeroth entry. Index \(j=n-1\) in d uses \(b_{n+1}\), present even at \(n=137\). The \(V_n\) array in P 256 instead starts with \(V_1\) at index 0. Thus P 262 compares \(D_n\) with the difference of \(V_{n+1}\) and \(V_n\). Overlap there is a consistency check, while P 261 supplies the strict signs. P 257 handles the missing \(n=1\) difference. P 270–273 covers \(10\le n\le137\), with an extra bound starting at 12. P 295–296 separately checks \(n|D_n-D|\) from 12 through 137. The repeated calculation R 72 calls the **same** shape function after regenerating its inputs with different radius and cutoff.

**T 269–280, S 152–156, P 282–293.** Let \(m=L+x\), \(L=136\). For \(i=1,\ldots,L-1\), write \(a_i=2(m-i)\) and \(p_i=2m-i-1\). The running pair after index \(j\) is
\[
 Q_j=\prod_{i=j}^{L-1}p_i,\qquad
 P_j=Q_j\sum_{k=j}^L d_k\prod_{i=j}^{k-1}\frac{a_i}{p_i}.
\]
At \(j=L\) it is \((1,d_L)\). P 286 multiplies the numerator by \(a_j\), P 287 multiplies the denominator by \(p_j\), and P 288 uses the **updated** denominator to add \(d_j Q_j\). All factors \(p_i\) have positive constant and linear coefficients. At \(j=1\) each summand has highest coefficient \(2^{L-1}d_k\) exactly. The coefficient of degree \(L-1\) in \(P_1-Q_1\sum d_k\) therefore cancels for the true coefficient vector. Interval dependence does not justify setting a ball containing zero equal to zero in general. Here the identical linear expression in the same \(d_k\) does. The explicit test P 290 checks consistency before P 291 truncates. The multiplier \(L+1+x=n\) restores degree at most \(L-1\), and P 293 checks every needed coefficient. Positivity of the denominator then implies the bound everywhere on \(x\ge0\).

**T 282–286, S 158–163, P 276–281 and 294–296.** For \(j\le m\),
\[
 (m+1)(1-q_{m,j})
 \le\frac{m+1}{m}\frac{(j-1)(j-2)}2\le(j+2)^2.
\]
Indeed \(i<j\) implies \(2m-i-1\ge m\). For \(j>m\), the left side is \(m+1\le j\). After multiplication by \(j(j+1)(j+2)\) the cost is at most \((j+2)^5\). The first omitted \(j=L+1\) corresponds to \(k=L+3\). P 279 starts exactly there. It uses the polynomial balls summed with the **joint** fifth-moment allowance, so there is no assumption of independent decay beyond the finite list. The degree-three allowance in P 281 includes the unknown tail as well. Adding .009 and .0001 gives .0091, less than .011. Together with \(.0245<D<.0246\) this implies \(.021<D_n<.034\) at all remaining \(n\). The finite and infinite tests both cover \(n=137\).

**T 288–295, S 163–172, P 256–268.** Summing \(1/((2m-3)(2m-1))\) over \(m\ge n\) gives \(1/(2(2n-3))\). Bounding \(1/m\) by \(1/n\) proves the stated estimate. The first eleven values and the strictly increasing tail with limit between .2476 and .2477 isolate both sharp extrema. For \(n\ge11\), \(D_{n-1}\) lies in the range already checked, \(V_{n-1}>.24\), and
\[
 .034(n+1)<.72(2n-5).
\]
The positive gap is increasing from \(n=11\). This gives \(V_n/V_{n-1}<c_{n+1}c_{n-1}/c_n^2\). As \(V_{n+1}/V_n>1\), the desired strict log-convexity follows. At \(2\le n\le10\), P 264–267 multiplies by the correct normalization because \(n(2n-1)-(n+1)(2n-3)=3\). The sign reversals at 3 and 5 are both strict.

## 2. An exact difference identity and all-order averages

For \(f\) analytic on a disk of radius greater than one, define
\[
 W_m(f)=-[x^m]f(U(x))/c_m,\qquad
 F_{r,n}=W_{n-r}(f^{(2r)}),\qquad C_r=-f^{(2r+1)}(1),\qquad n\ge r+1.
\]
Here \(F_{0,n}=V_n,\ F_{1,n}=D_n,\ C_0=S,\ C_1=D\) when \(f=\mathcal D\). Since \(0\le q_{m,k}\le1\) and \(q_{m,k}\to1\), absolute convergence of each derivative gives \(F_{r,n}\to C_r\) for fixed \(r\).

Write \(g(u)=f(u)+(1-u)f'(u)\). The chain rule gives
\[
 g(U)=f(U)+2(1-x)\frac{d}{dx}f(U),\qquad
 \frac{d}{dx}g(U)=f''(U)/2.
\]
Comparing coefficients in the first identity via \(c_{m+1}/c_m=(2m-1)/(2m+2)\) gives \(W_m(g)=(2m-1)(W_{m+1}(f)-W_m(f))\). The second gives \(W_m(g)=W_{m-1}(f'')/(2m-3)\) for \(m\ge2\). Therefore
\[
 F_{r,n+1}-F_{r,n}
 =\frac{F_{r+1,n}}{(2n-2r-3)(2n-2r-1)},\qquad n\ge r+2.             \tag{1}
\]
The domain matters. For \(m=1\), \(W_0(f'')\) is undefined.

Let \(T_{0,n}=1\) and
\[
 T_{p,n}=\frac{1}{2^p p!\prod_{i=1}^p(2n-2i-1)}\quad(n\ge p+1).
\]
Cancellation gives
\[
 T_{p,n}-T_{p,n+1}=\frac{T_{p-1,n-1}}{(2n-3)(2n-1)}\quad(p\ge1).
\]
The following exact formula holds for every \(p\ge1,\ n\ge p+1\),
\[
 V_n=\sum_{r=0}^{p-1}(-1)^r C_r T_{r,n}
            +(-1)^p T_{p,n}R_{p,n}.                                 \tag{2}
\]
Here \(R_{p,n}\) is a convex average of the values \(F_{p,m}\) with \(m\ge n\), with positive weights and \(R_{p,n}\to C_p\). Indeed, (1) summed to infinity at \(r=0\) expresses \(V_n\) as \(C_0\) minus the weighted sum of \(F_{1,m}=W_{m-1}(f'')\). The denominator weights sum to \(T_{1,n}\). Induct by applying the same expansion to \(f''\) starting at \(m-1\), now to depth \(p-1\). Each sum of weights equals the corresponding \(T_{r,n}\) by the telescoping identity. The final values of \(W\) are evaluated at indices at least \(n-p\), giving precisely the rows \(F_{p,m}\) for \(m\ge n\). These sums are absolutely convergent since all fixed-order rows are bounded. This proves (2) and an expansion to arbitrary fixed order. It makes no assertion of convergence as \(p\to\infty\) with fixed \(n\).

For the particular \(f\) here one also has the explicit bound
\[
 |R_{p,n}|\le\sum_{k\ge 2p+1}\frac{k!}{(k-2p-1)!}|b_k|
 \le \|f\|_\eta\left(\frac{2p+1}{\mathrm e\log\eta}\right)^{2p+1}.
\]
The first inequality follows from \(q\le1\), the second by maximizing \(k^{2p+1}\eta^{-k}\) over nonnegative real \(k\). This bound permits finite error estimates without high-degree cancellations.

## 3. An exponentially accurate truncation with growing depth

Let \(\delta=\eta-1>0\). A different bound for the factorial moment follows by retaining one term of \((1+\delta)^k\), giving
\[
 \frac{k!}{(k-2p-1)!}\le (2p+1)!\,\eta^k/\delta^{2p+1}.
\]
Thus for every \(1\le p<n\) the absolute error in stopping (2) just before term \(p\) is at most
\[
 \|f\|_\eta\frac{(2p+1)(2p-1)!!}
 {\delta^{2p+1}\prod_{i=1}^p(2n-2i-1)} .                             \tag{3}
\]
In particular the contraction argument for the function determines the precision of a large-order coefficient expansion without any further smoothness assumption.

Take \(\eta=17689/16384\) and \(\|f\|_\eta<2.201\) from the [separate integer certificate](../computations/wiener105.py) and [transcript](../computations/wiener105.log). Here \(\delta=1305/16384\). For \(n\ge160,\ p=\lfloor n/160\rfloor\), (3) gives
\[
 \left|V_n-\sum_{r=0}^{p-1}(-1)^r C_r T_{r,n}\right|
 < 46(2p+1)\exp(-p).                                                 \tag{4}
\]
Indeed write \(H_p=\prod_{j=1}^p(j-1/2)\). The trapezoid inequality for the concave logarithm on the unit subintervals of \([1/2,p+1/2]\) gives
\[
 \log H_p\le\int_{1/2}^{p+1/2}\log t\,dt+
    \frac{\log(1/2)-\log(p+1/2)}2
    =p\log(p+1/2)-p < p\log p-p+1/2 .
\]
Consequently \((2p-1)!!=2^pH_p<\sqrt{\mathrm e}(2p/\mathrm e)^p\). Every denominator factor in (3) exceeds or equals \(317p\), \(317\delta^2>2\), and \(2.201\sqrt{\mathrm e}/\delta<46\). This proves (4). If only A 36 and the smaller radius \(\eta=(201/200)^2\) are used, (3) is still valid with \(\|f\|_\eta<2\).

For a rate bound set \(N=n-1\). The double-factor ratio in (3) equals \(H_pH_{N-p}/H_N\). The midpoint bound for the concave logarithm on each unit interval of \([0,N]\) gives \(H_N\ge (N/\mathrm e)^N\), including the integrable endpoint at zero by a limit. Combining with the trapezoid upper bound gives
\[
 \frac{H_pH_{N-p}}{H_N}\le
 \mathrm e\left(\frac{p}{N}\right)^p\left(1-\frac{p}{N}\right)^{N-p}.
\]
Here take \(0<p<N\). For \(p/N\to\delta^2/(1+\delta^2)\), the limit superior of the \(n\)-th root of the absolute error in (3) is at most \(1/(1+\delta^2)\), by taking logarithms. This is an upper bound for the rate. It applies to \(V_n\), with exact derivatives in its expansion. It makes no assumption about the cost or conditioning of computing the high derivatives.

## 4. A different infinite check of Theorem 98

We use the degree-439 polynomial \(P\) and a bound
\[
 \sum_{k\ge0}|[u^k](f-P)|\eta^k\le e=3.2\cdot10^{-24},
 \qquad \eta=(201/200)^2 .
\]
A 14–37 recomputes these data with the earlier absolute-series solver, retaining all polynomial intervals. Its Taylor and Newton proposals are checked for the appropriate parity. The proof below shares this original input and interval library. It uses neither the old shape test nor a polynomial inequality in the continuous variable \(n\).

**Error at every derivative row.** A 40–63 bounds the error in \(F_{r,n}\) caused by replacing \(f\) by \(P\), simultaneously for every \(n\ge r+1\). The same bound applies at the limiting value \(C_r\). Namely with \(j=2r+1\), the uniform error is at most
\[
 e\sup_{k\ge0} k^j\eta^{-k}
 \le e\left(\frac{j}{\mathrm e\log\eta}\right)^j .
\]
This is the earlier \(q\le1\) argument, now applied only to the error. For \(r=4\) it costs less than .157. The polynomial center \(-P^{(j)}(1)\) is summed directly in balls. Individual enclosures in the transcript include
\[
 \begin{aligned}
 .2476&<C_0<.2477,& .0245&<C_1<.0246,\\
 |C_2+.00815121640|&<1.4\cdot10^{-12},&
 |C_3+1.826727|&<4.1\cdot10^{-7},\qquad -114<C_4<-112 .
 \end{aligned}
\]

**Finite interval.** For \(m=n-r=1,\ldots,550\), A 48–76 composes the *polynomial* \(P^{(2r)}\) with the explicit binomial series of \(U\) through degree 550. Its constant is zero for \(U\), so no higher powers of \(U\) can affect the results. Only \(P\) is so truncated. The joint bound above covers the error even at indices outside the stored degree. A checks 2,192 overlaps from (1), which test the implementation separately from the exact chain rule. Late and early inequalities are checked on enclosures with the full allowance.

**Infinite interval.** To prove \(F_{4,n}<0\) for all remaining indices, expand the degree-431 polynomial \(P^{(8)}\) around \(1\). At powers \(m\ge550\), every even term in \(\sqrt{1-x}\) contributes zero because it is a polynomial of degree at most 215 in \(x\). The odd terms give
\[
 W_m(P^{(8)})=\sum_{j=0}^{215}(-1)^{j+1}P^{(9+2j)}(1)\,T_{j,m}.
\]
Indeed the signed quotient \([x^m](1-x)^{j+1/2}/c_m\) starts at \(-1\) for \(j=0\), and the ratio of successive quotients from \(j-1\) to \(j\) is \(-(2j+1)/(2m-2j-1)\). Division by \((2j+1)!\) in the Taylor expansion gives the claimed weight. Every \(T_{j,m}\) with \(j\ge1\) decreases in \(m\). A 77–92 bounds the absolute sum starting at \(j=1\) by its value at 550, below 4.4. The center \(-P^{(9)}(1)\) with the norm allowance already added is the interval reported for \(C_4\). Thus \(F_{4,n}<-107\) for \(n-4\ge550\). No unknown very high derivatives of \(f\) were used in the shifted polynomial computation.

**Consequences for lower rows.** Direct signs for \(n\le554\) and this uniform estimate give \(F_{4,n}<0\) for \(n\ge22\), with \(F_{4,21}>0\). Hence by (1)
\[
 C_3<F_{3,n}\le F_{3,22}<-.80\qquad(n\ge22).
\]
The finite signs give \(F_{3,18}>0\), \(F_{3,n}<0\) for \(19\le n\le22\). Thus \(F_{2,n}\) decreases strictly from order 19 to \(C_2\), crossing zero between 51 and 52, since \(F_{2,51}>0>F_{2,52}\). In particular the scaled first differences \(D_n=F_{1,n}\) have their last local maximum at \(n=52\), then decrease strictly to \(D\). Furthermore \(-.009<F_{2,n}<.009\) for \(n\ge22\) by the limit and \(F_{2,22}<.009\). Telescoping (1) one level higher gives
\[
 n|D_n-D|<\frac{.009\,n}{2(2n-5)}<.0026\qquad(n\ge22).
\]
This proves both late inequalities of T 263–264. A 93–112 includes all necessary finite tests at the earlier indices, including the log-convexity comparisons computed with the original \(c_n\) factors. Thus the proof of Theorem 98 may use this argument in place of T 269–286.

## 5. Optimal constants for two error estimates

Set \(z_n=V_n-S+D T_{1,n}\), \(y_n=z_n-C_2 T_{2,n}\). For **every \(n\ge12\)**,
\[
 \boxed{\quad 2n(2n-3)|z_n|<-\frac{C_2}{8},\qquad
 0<y_n<-C_3 T_{3,n} .\quad}                                         \tag{5}
\]
The two constants on the right are best possible. Numerically \(-C_2/8\) lies within \(1.7\cdot10^{-13}\) of \(0.001018902050\). In the first estimate this replaces .011 in Theorem 98. The second controls the sign and magnitude of the next error on the scale \(1/[48(2n-3)(2n-5)(2n-7)]\). The first residual \(z_n\) is negative at \(n=12\), positive from 13 through 18 and negative from 19 onward. Both upper bounds fail at 11.

For the proof, (2) at orders 2 and 3 gives
\[
 z_n=T_{2,n}R_{2,n},\qquad y_n=-T_{3,n}R_{3,n},\qquad
 R_{2,n}=C_2-\frac{R_{3,n}}{6(2n-7)}.
\]
For \(n\ge22\), the row bounds and convexity give \(C_3<R_{3,n}<-.80\). This proves the second estimate. For \(n\ge23\) we also have \(R_{2,n}<0\) since \(1.827/(6\cdot39)<.00815\). This last numerical comparison would fail at 22, which the code tests directly. The following argument gives the entire negative tail from 19.

In fact \(F_{2,n}\) decreases strictly for \(n\ge19\). The average \(R_{2,n}\) is obtained by first averaging \(F_{2,k}\) for \(k\ge m\) with weights proportional to \(1/((2k-5)(2k-3))\), then averaging the resulting numbers for \(m\ge n\) with weights proportional to \(T_{1,m-1}/((2m-3)(2m-1))\). This follows directly from the two summations in (2). At each level the weights before normalization do not depend on the starting index. Removing the first entry of a strictly decreasing sequence strictly lowers its weighted average. Thus \(R_{2,n}\) decreases for \(n\ge19\), and the finite sign at 19 proves negativity thereafter.

For \(n\ge22\) we have \(-R_{3,n}>.80>15(2n-7)(-C_2)/n\), by \(-C_2<.00816\). Substitution gives \(0<-R_{2,n}<(-C_2)(1-5/(2n))\). Hence
\[
 2n(2n-3)|z_n|=\frac{n|R_{2,n}|}{4(2n-5)}<-\frac{C_2}{8}.
\]
For \(11\le n\le22\) A 113–134 checks the two bounds and the stated signs directly, with a separate fractional binomial evaluation for each of the three scale factors. It confirms strict failures of both upper bounds at 11. Finally \(R_{2,n}\to C_2\) and \(R_{3,n}\to C_3\), proving the sharpness claims.

I tested altered calculations in memory using the same polynomial input. A cutoff of 400 failed the shifted-polynomial budget. Shifting a factor in (1) failed the very first overlap. Moving one log-convexity exception and deleting the positive first residual at 18 both failed. A one-factor change in the third error scale initially escaped the broad inequalities, so I added the independent comparison at A 117–122. With that check the altered scale fails at \(n=11,\ j=3\). The archived program contains the correct scale and passes the additional tests.

These statements concern the normalized sequence formed from the \(A_n\). They imply no convergence result for the separate coefficients \(B_n\).
