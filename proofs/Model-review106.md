# Exact growth in the comparison problem and a test for the physical series

Theorem 101 survives review. Its nonconvergence argument works in the comparison problem. Parts II and III below compute the first two factorial orders and the exact Borel radius in that problem. Part IV gives a test for the filter involving only fixed-position delayed data. I have not established its lower-bound hypothesis for the filter.

## I. Line audit

T, M and R refer respectively to [Regular105.tex](../paper/Regular105.tex), [Model105.md](Model105.md) and [Regular105.md](Regular105.md). Lines count blanks. The local logarithm is the one near 1 with value 0 at 1. The parameter \(a>0\) is fixed throughout the comparison problem. The constants need not be uniform as \(a\) tends to zero.

**T 225–235, M 3–15.** With \(p=e^h,\ L_h=(p-1)/h\), the substitution is \(X=-\xi(p+L_h\xi^2)^{-1/2}\), analytic near \((h,\xi)=(0,0)\) with \(L_0=1\). The transverse coordinate \(U=2T-T^2\) is locally invertible at \(T=0\) and the forward map in \(U\) is \((U-\xi^2)/r\). Both diagonal derivatives there are nonzero. The transverse *backward* factor \(r\) holds at prescribed \(\xi\), not as a bound on the full matrix. The derivative of the second iterate, not a second derivative, is the multiplier matrix under discussion.

**T 237–242, M 10–15.** In the variable \(q=\xi^2\), the first substitution is \(q\mapsto q/(p+L_h q)\). Its reciprocal obeys \(v\mapsto pv+L_h\), which sends \(v=(e^{hy}-1)/h\) to the value at \(y+1\). The nonzero two-step fixed point near zero for small \(h\ne0\) is \(q=-h\), since \(p+1\ne0\). At that point the square-root denominator is 1, \(X=-\xi\), \(U=-h/(1-r)\), and \(X'=-p(p+L_h\xi^2)^{-3/2}=-p\). The double multipliers are \(p^2,r^{-2}\). They are distinct for small \(h\) at fixed \(a>0\). Thus the quotient \(h/\log(p^2)\) extends to \(1/2\). This argument only needs a local complex cycle. The radius will be taken on the physical positive ray.

**T 242–248, M 17–27.** The solution \(U=G_h(y)\) satisfies \(G_h(y)-rG_h(y+1)=q_h(y)\) by subtraction of absolutely convergent sums. Its derivative in \(y>0\) is strictly negative by termwise differentiation on compact subsets. The summand at \(j=0\) diverges at zero. Dominated convergence gives the limit zero at infinity, including \(h=0\). Thus \(Y(h)\) exists uniquely. In \(v=\sqrt h\,e^{-hy/2}\) the forward shift acts by \(v\mapsto-e^{-h/2}v\) with the indicated sign character for \(\xi\). The even series for \(G_h\) converges normally for \(|v|<\sqrt h\) by comparison with \(r^j e^{-hj}|v|^2/(1-|v|^2/h)\). Nonnegative coefficients exclude \(G_h(v)=1\) at every smaller modulus than the positive crossing. At that crossing \(G_h'(v)>0\), so \(1-\sqrt{1-G_h(v)}\) has a genuine square-root singularity. The simultaneous crossing at the negative point causes no change in the radius. For the stationary equations the product of the spatial derivative and \(U''=-2\) is nonzero. This checks both simplicity and the radius assertion.

**T 250, M 29 and R 111–123.** Take a fixed \(y\)-disk with \(\Re y\ge Y_0/2\) and choose \(c\) so that \(|h(y+j)|\le\pi\) on \(|h|\le c/(1+j)\). The removable quotient \(h(y+j)/(e^{h(y+j)}-1)\) is uniformly bounded there. For \(h>0\), use \(|e^{h(y+j)}-1|\ge e^{h(\Re y+j)}-1\). Thus the claimed majorant is valid in both uses. Finite roots through index \(N\) are taken on the common disk \(c/(1+N)\). First cut off the uniformly summable tail in \(j\), then let \(N\) grow for the fixed prefix. This gives uniform convergence to \(G_0\), and Cauchy on a smaller spatial disk gives convergence of derivatives. The map \(y\mapsto y-(G^{[N]}_h(y)-1)/G'_0(Y_0)\) maps a smaller disk into itself and contracts with factor at most \(1/2\) after shrinking that disk and increasing \(N\). Comparing successive roots costs at most twice the discrepancy of these maps, \(O(r^N)\), and the positive-ray root comparison holds in the same small-mesh range. Cauchy in \(h\) bounds the coefficients of the increments at fixed degree \(k\) by \(C_k r^N(2+N)^k\). For the equation itself, the summands give \(C_k r^j(1+j)^{k-1}\). Both sums converge, also after any fixed number of spatial differentiations on smaller disks. This justifies the formal limit in the implicit equations. R 111–123 gives the actual factorial remainder by telescoping. Only small positive \(h\) is needed for that conclusion. No common nonshrinking complex parameter disk is used.

**T 254, M 31–36.** The residues of \(t/(e^t-1)\) at \(\pm 2\pi i\) are \(\pm 2\pi i\). The coefficient of the two polar parts is \(-\sum_{\zeta=\pm2\pi i}\zeta^{-n}\). The pair adds at even indices and cancels at odd ones. The moment generating function has principal part \(e^{aY_0}/(a-t)\), with coefficient \(e^{aY_0}a^{-l-1}\). The constant \(a^{-1}\) is harmless in M 34. There are no other poles of that same modulus. The absolute estimates in the old proof are valid. Part II uses the signs and full leading constants.

**T 256–263, M 38–48.** The term \(k=0\) is \(G_0(Y_0+V)-1\) and cannot be included in the polynomial-power calculation for \(k\ge1\). It is controlled by analyticity in the center variable. Compositions of \(m\) into \(l\) positive parts count exactly \(\binom{m-1}{l-1}\), and \(\prod_i m_i!\le m!\). Taylor bounds for the analytic function absorb the exponential dependence on \(l\). The resulting \(B_1^n(n!)^s\) is negligible compared with \(A^{-n}(n-1)!\) for \(s<1\), \(A>0\), by the ratio test. The \(k=n\) term uses the constant value \(V(0)=0\).

**T 264–272, M 48–59.** The binomial times the shifted moment has the stated bound by cancelling \((k-1-l)!\). For \(k=1<n\) the coefficient is zero. At \(m=n-k\ge1\) one gets a ratio bounded by \(CB_2^m (m!)^s(n-m-1)!/(n-1)!\). Since \(\binom{n-1}{m}\ge1\), this is at most \(CB_2^m/(m!)^{1-s}\). The first expression tends to zero for each fixed \(m\). The second dominates summably for \(s<1\) only. The zero extension for \(m\ge n\) is legitimate. Thus the nonzero even leading term cannot be cancelled under the assumed smaller order. Both analytic substitutions \(h=-\log(1-\epsilon)\) and its inverse fix zero and have nonzero derivative. In either direction Cauchy bounds for powers and the finite convolution at each order preserve the claimed coefficient class. The degree shift and its inverse cost at most a polynomial in \(n\) on this scale. The old argument correctly gives exact Gevrey order, without claiming an exact factorial base.

**T 274–275, M 61.** The decoupled \(r=0\) check follows directly from \(q_h(Y)=1\). It is a separate scalar example since the original forward map divides by \(r\). The finite physical computations are not evidence of a proved lower bound. No term of the model is silently substituted for the physical delayed data below.

## II. Theorem 104, a contour calculation of the leading factorial terms

Write \(Y_n=[h^n]\widehat Y\), \(d=G'_0(Y_0)<0\), \(e=G''_0(Y_0)>0\), \(c_1=-1/(2(1-r))\), \(A=2\pi a\), and
\[
 \lambda_\pm=\pm i A,\qquad T_n=\lambda_+^{-n}+\lambda_-^{-n}.
\]
The following estimate includes both parities.
\[
 \boxed{\displaystyle
 Y_n=\frac{e^{aY_0}}{d}(n-1)!\,T_n
 -\frac{c_1 e^{aY_0}}{d^2}\left(a-\frac e d\right)
      (n-2)!\,T_{n-1}
 +O\big(A^{-n}(n-3)!\big).}                                      \tag{1}
\]
In particular \(T_{2j}=2(-1)^j A^{-2j}\) and \(T_{2j+1}=0\). Since \(a-e/d>0\), the second term gives a nonzero leading coefficient on the odd subsequence. The leading sign at odd order \(2j+1\) is the opposite of that at \(2j\).

On a fixed small disk around \(Y_0\) write the formal equation as
\[
 F(y)+\sum_{k\ge1} f_k(y)h^k=0,\qquad
 F(y)=G_0(y)-1,\qquad
 f_k(y)=g_k\sum_{j\ge0}r^j(j+y)^{k-1}.
\]
In particular \(f_1=c_1\). Subtraction of the poles identified in Part I gives, uniformly there, for some \(\delta>0\),
\[
 f_k(y)=-e^{ay}(k-1)!\,T_k+
 O\big((k-1)!(A+\delta)^{-k}\big).
\]
For the moment term use any circle of radius strictly between \(a\) and \(|a+2\pi i|\) after subtracting \(e^{ay}/(a-t)\). For the Bernoulli term use any radius strictly between \(2\pi\) and \(4\pi\) after subtracting the two poles. Their product has the asserted exponential gap. Cauchy in \(y\) gives the same error rate for each fixed spatial derivative on smaller disks.

Let \(\Gamma\) be a small positively oriented circle enclosing the simple zero of \(F\) and no other zero. The root at degree \(n\ge1\) satisfies
\[
 Y_n=\sum_{p=1}^n \frac{(-1)^p}{p}\frac{1}{2\pi i}
 \oint_\Gamma
 \frac{\sum_{k_1+\cdots+k_p=n,\ k_i\ge1}\prod_i f_{k_i}(y)}
 {F(y)^p}\,dy .                                                   \tag{2}
\]
Indeed truncate the equation to degree \(n\) first, use the argument principle for its root at small \(h\), subtract the unperturbed root, and integrate \(y\,\partial_y\log(1+\sum f_k h^k/F)\) by parts on the circle. The logarithm is single valued there for each finite truncation at small enough \(h\). Extracting degree \(n\) needs no uniform radius in \(n\).

The \(p=1\) term is \(-f_n(Y_0)/d\). For \(p=2\) and \(n>2\), the two endpoint compositions contribute the single residue
\[
 c_1\left(\frac{f'_{n-1}(Y_0)}{d^2}
               -\frac{e f_{n-1}(Y_0)}{d^3}\right).
\]
The rest of the \(p=2\) sum costs \(O(A^{-n}(n-3)!)\), since
\(\sum_{j=1}^{N-1}\binom Nj^{-1}=O(1/N)\) by separating \(j=1,N-1\) and bounding each interior term by \(\binom N2^{-1}\).

For every \(p\ge1\) the positive convolution of \(p\) copies of \((k-1)!\) at \(n\) is at most \(3^{p-1}(n-p)!\). Induct using \(\sum_{j=0}^{N}\binom Nj^{-1}\le3\), valid also at \(N=0,1\). Thus terms \(p\ge3\) cost at most \(A^{-n}\sum_{p=3}^n C^p(n-p)!\) for a fixed \(C>0\). After division by \((n-3)!\) this sum is bounded by \(C^3 e^C\) since \((n-p)!/(n-3)!\le 1/(p-3)!\). Substitution gives (1).

## III. Mesh conversion and exact Borel radii

Let \(\mathcal L(\epsilon)=\tfrac12\log(h/\epsilon)-\tfrac12 h\widehat Y(h)\), with \(h=-\log(1-\epsilon)\). Then
\[
 \boxed{\displaystyle
 [\epsilon^{n+1}]\mathcal L
 =-\frac{e^{aY_0}}{2d}(n-1)!
 \sum_{\lambda=\lambda_\pm}\lambda^{-n} e^{\lambda/2}
 + O\big(A^{-n}(n-2)!\big).}                                     \tag{3}
\]
The exponential phase is essential. Even if one parity cancels at the leading scale, at least one parity has a nonzero leading term for each \(a>0\).

Here is an elementary justification of the phase factor. Put
\(\phi(z)=-\log(1-z)/z\) and \(P_{n,j}=[z^j]\phi(z)^{n-j+1}\), \(0\le j\le n-1\). The \(\binom nj\) weak compositions of \(j\) into \(n-j+1\) slots have weights \(\prod_i(1+k_i)^{-1}\) in \(P_{n,j}\). If the \(j\) stars among the \(n\) symbols are never adjacent, the weight equals \(2^{-j}\). The proportion with an adjacent pair is bounded by \(j(j-1)/n\) by summing over the \(n-1\) possible pairs, with the claim direct at \(n=1\). Thus
\[
 0\le Q_{n,j}:=\frac{(n-j-1)!}{(n-1)!}P_{n,j}\le\frac{j+1}{j!},
 \qquad
 \left|Q_{n,j}-\frac{2^{-j}}{j!}\right|
 \le\frac{(j+1)(j^2+j)}{n j!}.
\]
Indeed \((n-j-1)!\binom nj/(n-1)!=n/((n-j)j!)\) and \(n/(n-j)\le j+1\). The bound on the difference also holds for \(j\ge n\) after extending \(Q\) by zero. For \(\lambda=\pm iA\), summation against \(\lambda^j\) gives \(e^{\lambda/2}+O_A(1/n)\). In the leading term of \(h\widehat Y\), index \(k=n-j\) supplies the factor \(\lambda^{-n}\lambda^j\). The error of the one-term approximation to \(Y_k\) costs at most \(C A^{-k}(k-1)!/k\) for all \(k\ge1\). Its relative contribution on the absolute scale \((n-1)!A^{-n}\) is at most
\[
 C\sum_{j=0}^{n-1}\frac{A^j Q_{n,j}}{n-j}
 \le \frac Cn\sum_{j\ge0}\frac{A^j(j+1)^2}{j!}.
\]
The analytic terms involving \(Y_0\) and \(\log(h/\epsilon)\) are exponentially bounded in \(n\) and therefore negligible on this scale. This proves (3).

There is a stronger boundary conclusion. For the exponential Borel transform \(\mathscr E f(t)=\sum f_n t^n/n!\), one has
\[
 \mathscr E\widehat Y(t)
 =-\frac{e^{aY_0}}d\sum_{\lambda=\lambda_\pm}\log(1-t/\lambda)+H_1(t),
\]
\[
 (\mathscr E\mathcal L)'(t)
 =\frac{e^{aY_0}}{2d}\sum_{\lambda=\lambda_\pm}
 e^{\lambda/2}\log(1-t/\lambda)+H_2(t).
\]
Both errors have absolutely convergent Taylor series on the closed disk \(|t|\le A\) by the \(O(n^{-2})\) scaled coefficient errors from (1) and (3). Each radial logarithmic divergence at \(t=\lambda_\pm\) therefore persists, since the other logarithm is bounded there and the displayed amplitudes never vanish. The exact Borel radius is \(A=2\pi a\) for both series. This is a statement from *inside* the disk. It does not assert analytic continuation of the remainders across the boundary.

## IV. Theorem 105, testing the physical series before moving the fold

Work directly in \(\epsilon\) for this part. Let \(F(\epsilon,y,T)\) be the unscaled scalar stationary residual obtained by eliminating the first row as in [Constant103](Constant103.md), Part 4, with the delayed data of the exact normalization of R 7–20. The symbol \(T\) here denotes the current physical center. Put \(z_0=(\omega,T_c)\) at the critical fold and \(f_y=(F_0)_y(z_0)\). Thus
\[
 F_0(z_0)=(F_0)_T(z_0)=0,\qquad f_y(F_0)_{TT}(z_0)\ne0.
\]
Take norms on a sufficiently small fixed closed complex bidisk about \(z_0\), or on the corresponding \(y\)-disk for the delayed pair. The functions are continuous on the closed disks and holomorphic in the interiors. The coefficient functions \(F_j=[\epsilon^j]F\) are defined by the finite-chain limit on this bidisk. Indeed R 95–109 controls the delayed values on fixed smaller disks before the stationary solution is taken. Elimination uses analytic functions and a uniformly nonzero denominator \(2+\chi-T\). R 111–123 applied there gives convergence coefficient by coefficient in these disk norms. Equivalently one can work formally from those delayed coefficients.

**The fixed-position estimate.** Fix \(s>0\), \(\tau\in\mathbb R\) and write \(W_j=((j-1)!)^s j^\tau\), \(j\ge1\). Suppose that for \(1\le j\le n\)
\[
 \|F_j\|\le K R^j W_j,\qquad R\ge r_*>0 .
\]
Then, uniformly in \(R\) and \(n\ge2\), with constants allowed to depend on \(K,s,\tau,r_*\) and the critical disks,
\[
 \boxed{\displaystyle
 B_{n+1}=\frac{F_n(z_0)}{2 f_y}
              + O\big(R^n W_{n-1}\big).}                          \tag{4}
\]
The estimate also holds with \(F_j\) replaced in the hypothesis by the delayed pair \(D_j(y)=[\epsilon^j](\mathcal A_-,\mathcal T_-)(y+1)\) in the exact normalization. In this version the right side is
\[
 \boxed{\displaystyle
 B_{n+1}=\Lambda D_n(\omega)+O\big(R^n W_{n-1}\big),\qquad
 \Lambda=\frac{1}{2 f_y}
 \left(-\frac{(C_0)_{21}}{(C_0)_{11}},\,1\right) E_0 .}             \tag{5}
\]
Here \(C_0,E_0\) are the current and delayed Jacobians of the two residuals at the critical stationary point, in the variables of [Contour100](Contour100.md), Part 1. This \(C_0\) is evaluated at the fold, not at the equilibrium. In particular \((C_0)_{11}=2+\chi-T_c\ne0\). The identity
\[
                       \Lambda D_0'(\omega)=1/2                    \tag{6}
\]
follows because the spatial argument enters only through the delayed pair. A leading term proportional to spatial translation at the critical point has a nonzero projection.

**Proof.** The map sending a small perturbation \(U\) of \(F_0\) to the simultaneous zero of \(F_0+U,\partial_T(F_0+U)\) is an analytic functional near zero in the indicated norm. To see this, evaluate on a smaller bidisk. Cauchy gives bounded evaluation of the required derivatives, and the inverse of the critical Jacobian preconditions an iteration contracting on a fixed ball by continuity. Iteration is analytic in the perturbation and converges there uniformly. The derivative of the spatial solution is \(-U(z_0)/f_y\) since \((F_0)_T(z_0)=0\). The linearized delayed perturbation at fixed \(y,T\) after eliminating the width is \((-(C_0)_{21}/(C_0)_{11},1)E_0\,\delta D(y)\). The map from the delayed pair and direct mesh parameter to \(F\) is analytic on these disks by the same nonzero denominator. By R 20 the formal regular series divided by \(\epsilon\) is
\[
 \frac{\log(\ell_*/\ell)+b(h)\log(h/\epsilon)}{\epsilon}
 -\frac{h}{2\epsilon}\widehat\Omega_*(h).
\]
The analytic first quotient is removable at zero, and \(h/\epsilon=1\) there. The derivative with respect to \(U\) is therefore \(U(z_0)/(2 f_y)\), or \(\Lambda\delta D(\omega)\) in the delayed formulation. Treat the mesh itself as one additional scalar input with only its first coefficient nonzero, increasing \(K\) to at least \(1/r_*\). The linear mesh term does not enter at \(n\ge2\).

For clarity, the higher terms in this analytic functional admit symmetric multilinear bounds \(C^p\) in degree \(p\ge1\). On a ball of radius \(\rho\) with bound \(M\), restrict to \(\sum_{i\le p} z_i V_i\) with \(\|V_i\|\le1,\ |z_i|\le\rho/(2p)\). Cauchy's estimate for \(z_1\cdots z_p\), divided by \(p!\), gives \(M(2p/\rho)^p/p!\le M(2\mathrm e/\rho)^p\). This argument needs only ordinary finite-variable holomorphy.

For \(N\ge2\), one has \(\sum_{j=1}^{N-1}W_j W_{N-j}\le C_* W_{N-1}\). Indeed the factorial ratio is \(\binom{N-2}{j-1}^{-s}\). For \(j\le N/2\), the binomial is at least \(2^{j-1}\) by the product formula, and the power ratio \((j(N-j)/(N-1))^\tau\) is bounded by \(j^{\max(\tau,0)}\). Sum the geometric majorant and use symmetry. Induction bounds the \(p\)-fold positive convolution by \(C_*^{p-1}W_{n-p+1}\). Finally,
\[
 \frac{W_{n-p+1}}{W_{n-1}}
 \le \frac{(p-1)^{\max(-\tau,0)}}{((p-2)!)^s}
 \quad (2\le p\le n).
\]
Thus all degrees \(p\ge2\) cost \(O(R^n W_{n-1})\) in total. This proves (4) and (5). The same argument bounds all degrees \(p\ge m\) by \(O_m(R^n W_{n-m+1})\) for every fixed \(m\ge2\), if more projections must be retained.

**Consequences for convergence.**

* If \(R=1/A\), \(s=1\) and a bound holds at all orders with \(\limsup |F_n(z_0)|/(R^n W_n)>0\), the physical Borel radius is exactly \(A\). The degree shift, the factor \(n^\tau\) and division by \(n!\) cost only powers of \(n\) at the root scale. The same conclusion holds for the delayed hypothesis and \(\Lambda D_n(\omega)\). For any \(s>0\) the corresponding nonzero limsup implies exact coefficient Gevrey order \(s\).
* One can remove the need to know a common bound \(R\) in advance. For \(X_j=F_j\) or \(D_j\), define
\[
 R_n=\max\left(1,\max_{1\le j\le n}
             \left(\|X_j\|/W_j\right)^{1/j}\right).
\]
Call \(n\) a record if \(\|X_n\|=R_n^n W_n\). Write \(L X_n=F_n(z_0)/(2f_y)\) or \(L X_n=\Lambda D_n(\omega)\), respectively. At every record \(n\ge2\),
\[
 \left|B_{n+1}-L X_n\right|\le C n^{-s}\|X_n\| .                   \tag{7}
\]
This follows by using \(R=R_n\), \(K=1\) and \(W_{n-1}/W_n=O(n^{-s})\). Ordinary convergence of the physical series would force \(n^s|L X_n|/\|X_n\|\) to remain bounded at all records, since \(W_n\) dominates every geometric sequence. An unbounded subsequence of these ratios is a sufficient test for divergence. If the record sequence ends, this test is inconclusive.
* A finite-chain variant uses the approximation to the delayed coefficient functions before the last stationary solve. Let \(X_n^*\) use the degree \(m_0+n^2\) chain of R 125–127. On the fixed smaller disks above, the increment estimate in R 95–109 and R 115 yields
\[
 \|X_n-X_n^*\|\le C D^n n! e^{-\lambda n^2}
\]
for some \(\lambda>0\). For \(F\), compose the delayed finite chain with the fixed analytic elimination before applying the same argument. Thus \(\|X_j-X_j^*\|/W_j\) is bounded uniformly in \(j\) and is \(o(j^{-s})\). At records defined entirely by the \(X_j^*\), the true input norms still satisfy the hypothesis with \(R=R_n^*\) and some fixed \(K\ge1\). Consequently (7) holds with \(X_n^*\) on both sides. The disk norms in this version must themselves be bounded rigorously. A few samples on the real axis cannot substitute for them.

The test does not prove that an infinite sequence of records has a sufficiently large projection. The existence of a weight upper bound at some nonsharp exponential rate, as in Theorem 100, is insufficient. A useful remaining target is a sharp fixed-disk coefficient bound and a lower bound for the single critical projection in (5). In particular (6) isolates one direction in which uniform dominance would suffice.

## V. A record test covering every rate of radius-zero growth

There is a useful second choice of records. It avoids prescribing a positive Gevrey order for the lower bound. Keep either pair \(X,L\) from Part IV. Let
\[
 Q_n=\max\left(1,\max_{1\le j\le n}
           \big(j^2\|X_j\|\big)^{1/j}\right).
\]
A record now means \(Q_n^n=n^2\|X_n\|\). If \((Q_n)\) is bounded, the series of inputs converges in the indicated norm on a disk around zero. Analyticity of the stationary solution as a functional implies ordinary convergence of the formal physical series \(B\). This does not exclude a flat discrepancy between the sum and the selected physical solution.

If \((Q_n)\) is unbounded, then along all sufficiently large records,
\[
 \boxed{\displaystyle
 B_{n+1}=L X_n+O\big(\|X_n\|/Q_n\big).}                              \tag{8}
\]
Indeed, Theorem 100 and the pre-stationary estimate in Part IV give \(\|X_j\|\le C^j j!\) for some \(C\ge1\), after the change to \(\epsilon\). Include the direct scalar mesh coefficient at \(j=1\) in the maximum norm, as its size 1 is allowed by \(Q_n\ge1\). At fixed \(n\), let \(a_j\) be these input norms divided by \(Q_n^j\), for \(1\le j\le n\). Thus
\[
 a_j\le\min\!\left(j^{-2},\,C^j j!/Q_n^j\right),
 \qquad S_n:=\sum_{j\le n}a_j=O(1/Q_n).
\]
For the sum split at \(\lfloor Q_n/(2C)\rfloor\). The factorial majorant up to this cutoff starts at \(C/Q_n\) with ratios at most \(1/2\). Beyond the cutoff sum the inverse squares. Constants are uniform in \(n\).

Each positive composition of \(n\) into \(p\) parts has at least one part at least \(n/p\). Choose its position in at most \(p\) ways and determine its size from all the others. Bounding its weight by \((p/n)^2\) gives
\[
 \sum_{j_1+\cdots+j_p=n,\ j_i\ge1} a_{j_1}\cdots a_{j_p}
 \le \frac{p^3}{n^2}\, S_n^{p-1}.
\]
The analytic multilinear bounds of Part IV now give \(O(n^{-2}/Q_n)\) for the normalized sum of degrees \(p\ge2\), since \(S_n\to0\). Multiplying by \(Q_n^n\) proves (8).

In particular, a convergent \(B\) would require the projected ratios \(Q_n |L X_n|/\|X_n\|\) to remain bounded on all large records. In fact, the contribution of any geometrically bounded \(B_{n+1}\) to this ratio is \(O(n^2 C_1^n/Q_n^{n-1})\), which tends to zero. Thus unbounded projected ratios suffice for divergence even when \(\|X_n\|\) grows more slowly than every positive factorial order.

This statement also holds using the finite-chain inputs \(X_j^*\) alone for the records and on the right of (8). If \(Q_n^*\) is bounded, the difference series is entire by Part IV, so the bounded case applies. Otherwise replace \(Q_n\) by \(Q_n^*\) in the proof. The true normalized inputs still satisfy \(a_j\le C_2 j^{-2}\) because the differences have bounded \(j^2\)-weighted norms. The factorial upper estimate for the true inputs is unchanged. The same convolution argument gives the required bound for the nonlinear terms. The linear error is \(O((Q_n^*)^{n-1}/n^2)\), since \(\|X_n-X_n^*\|=O(n^{-2})\) and \(Q_n^*\ge1\). This proves the claim.

Only the factorial upper estimate for the input sequence and the analytic dependence of the output on that sequence were used in the convolution argument. Thus (8) also applies if the input norm controls a larger region and restriction to the collar is a bounded linear map, provided that the larger norm itself satisfies the factorial upper estimate. A larger norm can make the required projection lower bound harder to prove.


