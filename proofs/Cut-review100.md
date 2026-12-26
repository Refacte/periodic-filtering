# Compact sign decisions and strict positivity through the tie

Proof audit of [Cut99](../paper/Cut99.tex) and its numerical certificates. The line references include all blank lines. The conclusions of Theorems 81 and 82 survive this review under the cited earlier inputs. The compactness argument in 81 can be made into precise certificate tests. Those tests require an explicitly positive radius and clearance around the whole lifted domain. I give these details below, including a lower-cost rational way to select the last degree. The two all-order slope arguments in 82 are independent of the tie-specific determinant check. Changing their grouping or simply relaxing the exception at degree two can spoil the interval tests.

## Theorem 81

### Equations and the interior disk

* **1–8.** The input is a compact interval \(I\) of strictly positive, strictly subcritical rates with rational endpoints. The finite tests ask whether the **two** lists \(t_n,J_n\), \(n>0\), satisfy their respective inequalities simultaneously. Here \(J\) is the Jacobian of §331. A single negative entry rejects both tests. Every rate not having such a witness is a weak point for both lists. An exact zero need not be recognized at this stage.
* **10–14.** By §330 the average of the chord and the difference give \(Y/Q=e^{-u}(\cosh(\alpha h)+u S(\alpha h))\) and \(F=e^{-u}(\cosh(\alpha h)+(u-\lambda)S(\alpha h))\). Multiplying the hat equation by \(\lambda\) gives the first residual. Thus the delayed equations and their signs in line 13 are correct. At the stationary point \(h=1,\ u=\alpha(2+\chi)\). The change from the unscaled recurrence of §314 to \(t_1=1\) divides the degree-\(n\) coefficients by a positive \(n\)-th power, by §308. This fixes the jet free at first degree.
* **15–19, branch identification.** Use the complex disk algebra on \(|w|\le d\) and the maximum of the two sup norms. Restrict the pair to a closed ball about the exact polynomial \(P_N\) whose elements agree with its jets through \(N\ge1\). The residual vanishes through \(N\) on that affine space. Multiplication by a polynomial matrix \(M\) preserves that vanishing. For the difference \(v\) of two inputs, Schwarz's estimate gives \(\|v(z\cdot)\|\le\mu^{N+1}\|v\|\) on the same disk. The derivative bound gives the contraction constant by integration on the straight segment between inputs. At a fixed point, \(\|I-MA\|<1\) implies that the square matrix \(M\) is pointwise invertible. Thus the transformed equation enforces the original residual. The exact first jet and nonsingular higher divisors of §314 give the correct germ.
* **15–19, finite tests.** A concrete sufficient derivative test bounds \(I-MA\) and \(MB\) pointwise for independent vector errors of sup norm at most the proposed ball radius about \(P_N(w)\) and \(P_N(zw)\). Enclose the two complex errors by squares in each coordinate, allowing a harmless factor \(\sqrt2\) in their radii. Subdivide the argument disk and, as needed, these error squares. Evaluate the polynomial at the actual rate on each rate cell, preserving its exact analytic definition. The numeric data are enclosures of the exact jets, so no rounded Taylor polynomial is taken as the exact jet. Check the center residual separately. The norm of the inverse check may be bounded by maximum absolute row sum. For the existence proof the determinant of \(A\) is \(-e^{-u}\alpha^2 J\) in row and column order \((hu-G,F-K)\), \((h,u)\). At a weak point it has no zero on a slightly larger disk by §337 and \(d<R\). Choose an accurate rational polynomial inverse approximation, a small fixed error radius, then \(N\) large. Uniform convergence on the disk gives all strict tests, even with the independent error squares. Continuity gives the same inequalities on a sufficiently small closed rate interval about the point.

To make the delayed evaluations in the next step explicit, let \(C\) bound either coordinate on the closed interior disk from the validated polynomial and radius. At \(|w|\le d'<d\) truncate the jet after \(m\) and use
\[
 C\sum_{j>m}d^{-j}j(j-1)\cdots(j-k+1)(d')^{j-k}
\]
for derivative order \(k\). This geometric tail and its derivatives are computable. In particular, \(d'\) must bound the **shifted** arguments, including those at the fold. No assumption that the ordinary series converges at a strictly larger unshifted real argument is needed.

### The lifted analytic solution

* **21–27.** Require \(H>0,\ R>0,\ \mu R<d\) explicitly. Line 53 uses positivity of \(R\). This check is attainable and must be part of the acceptance test for an enumerated fold. At a genuine weak rate, with \(U=G(R)/H\), set \(\Phi(h,w)=F(h,G(w)/h)-K(w)\). Then \(J(h,G(w)/h)=\alpha^{-2} e^{G(w)/h}h\Phi_h(h,w)\). In the displayed row order and coordinates \((H,U,R)\), the determinant of the endpoint system is
\[
 H^2 e^U\Phi_w\Phi_{hh}/\alpha^2
\]
at a solution. This follows by using the \(U\) pivot \(H\) in row one. Both factors of \(\Phi\) are nonzero by the ordinary fold of §§338–339. A rational inverse proposal and interval contraction on a real box therefore work. Iteration supplies arbitrarily narrow enclosures of the exact triple at a fixed rate. For intervals use a uniform contraction and allow subdivision in the rate.
* **29–35.** At \(p=0\) both constant residuals vanish. The gradient of \(F-\nu hu\) is zero at \((H,U)\) because \(HF_h-UF_u=0\) and \(\nu=F_u/H\). This cancels the full linear part, including arbitrary \(A,B\). The terms with first derivative \(G'\) in the first row and \(K'-\nu G'\) in the second have **positive** sign because \(w-R=-Rp^2\). There is no missing factor of two in the Hessian remainder, whose scalar weight integrates to \(1/2\). Integral forms and their derivatives in \(A,B\) can be bounded by dividing the integration segment into intervals and summing length times range enclosures. The shifted segment \(zR(1-yp^2)\) lies inside the disk of radius \(\max(\mu R,\mu|w|)\) by convexity.
* **37, determinant.** Each column differentiation contributes \(p\) before row scaling. The two rows together divide by \(p^3\), giving determinant \(-e^{-u}\alpha^2 J/p\). The point \(p=0\) is removable. Its limit is nonzero by the simple square-root coefficient of \(J\), with negative coefficient in the incoming branch. At other points of \(L\) nonvanishing follows from the interior and boundary conclusions of §§337–339. The analytic square-root chart extends across zero and agrees with the rest of the branch on the interior of \(L\). Shrinking to a neighborhood of \(L\) preserves regularity by compactness.
* **37, checkable neighborhood.** One can avoid a domain recognition oracle. Enclose \(L\) by all closed squares of a rational mesh on \([-2,2]^2\) for which interval tests do not rule out \(\Re p\ge0,\ |1-p^2|\le1\). Include the one-square ring of neighbors and take this finite union as the test region, restricting to sufficiently small mesh. It contains the closed half-mesh thickening of \(L\) in its interior. Mesh refinement forces the union into any prescribed open neighborhood of \(L\) by compactness and consistency of the tests. Use rational subdivisions for all subsequent bounds. Insist on \(\mu R|1-p^2|<d\) there. A polygonal region slightly larger than this test region and contained in the regular domain can be chosen by a second mesh. Cauchy quadrature on its oriented boundary approximates the solution and inverse uniformly, with holes handled by the negative orientation. Poles and coefficients can be rational complex and conjugate-symmetric. This proves existence of the rational proposals used by the search. Cauchy quadrature is not an oracle that the search must evaluate on an unknown solution.
* **37, matching.** Write the two regular equations as \(\mathcal F(p,v)=0,\ v=(A,B)\). Check the two strict inequalities
\[
 \sup \|I-M(p)\mathcal F_v(p,v)\|<q<1,\qquad
 \sup \|M(p)\mathcal F(p,v_0(p))\|<(1-q)\eta
\]
on the test region, the first throughout the \(\eta\)-ball around the proposal \(v_0(p)\). This gives an analytic solution there by uniform iteration in the interior. At \(p=1\) the vector \((1-H,\alpha(2+\chi)-U)\) must lie strictly in the ball and satisfies the two equations. For fixed delayed data the undelayed Jacobian there is nonsingular. Hence the incoming branch agrees with the certified ordinary germ in a neighborhood by local uniqueness. This reasoning uses the original pair of equations and does not globally divide by \(h\). Conjugation symmetry ensures real Taylor coefficients.

### Tail index and exact finite signs

* **39–45.** Compute \(f'(0)\) in the \(p\) coordinate using \(h_p(0)=A(0), u_p(0)=B(0)\) and the explicit formula for \(J\) or \(t\). For a rational acceptance test take a strictly smaller positive \(b\) and a strictly larger \(M\) than required. If \(x\) lies outside the unit disk, let \(p_0=\sqrt{1-x/|x|}\) with the matching boundary value. Then \(\Re(p\overline{p_0})\ge0\) and
\[
 |p-p_0|^2\le |p-p_0|\,|p+p_0|=|x-x/|x||\le\delta .
\]
Both lips are allowed. A disk of radius \(\sigma\) about \(p=0\) is part of the certified region, so the Taylor coefficient bound there uses \(M\sigma^{-j}\).
* **47–53.** For a positively oriented outer circle the top lip contributes from \(1\) toward \(1+\delta\), with value \(f(-i\sqrt v)\), and the bottom lip returns with \(f(i\sqrt v)\). The imaginary jump is at least
\[
 2b\sqrt v-\frac{2Mv^{3/2}}{\sigma^3(1-v/\sigma^2)}
 \ge b\sqrt v .
\]
The outer circle costs at most \(M(1+\delta)^{-n}\) and the inner detour vanishes. Restricting the jump integral to \([0,1/n]\) is legitimate because the omitted jump is nonnegative. Using \((1+1/n)^{n+1}\le4\) gives exactly the claimed \(b/(12\pi n^{3/2})\).
* **53–59.** Since \(12\pi<48\), \(48Mn^2<b(1+\delta)^n\) suffices and remains true once \(n\delta\ge3\) by comparing successive factors. A witness index in a rejection cell and the two cutoff indices on a positive-tail cell suffice. Enumerate rational parameters, rational square meshes, rational test cells in the rate, proposals, and precision caps in parallel. Certify the closed cell and use its open interior for the cover, allowing rational extensions past the endpoints inside the strictly subcritical range. All certificate predicates can be required strict, with surplus for arithmetic. The two existence arguments cover every rate and hence some finite collection covers \(I\). Testing that a finite rational collection covers \(I\) is exact. The argument requires no uniform complexity bound.
* **63.** With \(Y=e^{X/4}\), \(r=Y^{-4},s=Y^{-2},\chi=(Y^2-1)/(Y^2+1)\). The unscaled §314 recurrence uses rational stationary switch data, rational exponential initial values from the chord identity and the multiplier radical. In particular, no exponential of a general rational function of \(X,Y\) is needed. At §341 the hyperbolic initial values are rational in \(Y\) and higher coefficients follow by differentiation. The original divisor is \(A(1-z^{n-1})(1-rz^{n+1})>0\), with nonzero stationary switch slopes and \(A>0\). For \(\beta=P/Q\), \(Q>0\), clearing powers of \(Y\) if necessary gives a positive polynomial radicand on the curve. Keep both numerator and denominator in linear radical form to avoid a spurious singularity at a zero of the conjugate denominator. If the two summands in either linear radical form have opposite signs, the squared difference \(A^2-CB^2\) determines the larger modulus, including exact cancellation.
* **65–68.** Remove identically zero polynomials, constants and powers of \(Y\) first. For a remaining irreducible factor, divisibility of \(\mathcal DP\) by \(P\) implies \(\mathcal DP=cP\) by total degree, including \(c=0\). The polynomial coefficient argument at line 66 excludes this possibility. Two coprime polynomials over \(\mathbb Q\) have no common component even after algebraic extension, by taking conjugates of any common factor. Their common points are algebraic by elimination. The stated Hermite–Lindemann theorem therefore excludes any such point on \(Y=e^{X/4}\), \(X>0\). This proves simplicity for each retained factor separately. At rational \(a>0\) exact specialization decides whether \(P(a,Y)\equiv0\), including an \(X-a\) factor. All remaining endpoint signs are decidable by precision refinement. Subdivide until either every factor excludes zero, or one derivative excludes zero and every other factor excludes zero. Simplicity, separation and compactness guarantee termination. At a root the sign of its factor is zero and the other signs persist across the bracket. Restore original multiplicities and the radical comparisons. Comparing the sign tests at the root and in the two adjacent open cells gives the actual boundaries, including an isolated failure of strict positivity with weak positivity on both sides.
* **70.** No global numerical cutoff has been established by this construction. The rational subroutine [cut99.py](../computations/cut99.py), lines 7–28, uses \(\lceil3/\delta\rceil\), doubles until success and performs an integer binary search. Its exact comparison clears positive denominators correctly. The predecessor check is meaningful only above the starting index, as coded. The example on lines 30–36 has \(|p|\le\sqrt2+1/2\) and \(f=-p+p^2/4\), so the supplied \(M=4\) is safe. It returns 3040 at \(\delta=9/1280\).

### A short integer calculation avoiding huge exact powers

The constructive last step can avoid raising rationals to an enormous integer power. For rational \(0<\delta<1\) define
\[
 \beta_0=\max\{\delta,\ 20\delta/(7(2+\delta))\},\qquad
 C=(48M/b)^2/\beta_0^3.
\]
Here \(\beta_0\) is local notation unrelated to the multiplier in §313. Let \(L\) be the least integer at least 12 with \(2^L>C\) and \(k=\lceil\log_2(L+1)\rceil\). A sufficient index is
\[
 \boxed{\displaystyle N=\left\lceil\frac{L+3k}{2\beta_0}\right\rceil .}
\]
Indeed \(\log_2(1+\delta)\ge\delta\) by concavity, and \(\log(1+\delta)\ge2\delta/(2+\delta)\) by differentiation. Also \(\log2<.7\) from the first four terms of the exponential series. Hence \(\log_2(1+\delta)\ge\beta_0\). For \(L\ge12\) one has \(3k\le L\) by checking the first block \(12\le L\le15\) and the left endpoints \(L=2^j,\ j\ge4\) of later blocks. Since \(\beta_0\le10\delta/7\) and \(\beta_0\le1\), we have \(N\delta\ge7L/20>3\) and \(N\beta_0\le L+1\). Therefore
\[
 (1+\delta)^{2N}\ge2^{L+3k}> C(L+1)^3
 \ge (48M/b)^2 N^3.
\]
Use the \(n^{-3/2}\) bound directly. Its sufficient inequality persists by the same ratio argument as in line 57. This selects a sufficient \(N\) with polynomial bit cost in the rational collar data because \(L\) is computed by bit lengths and at most one power-of-two comparison. The search for those input data and the subsequent checking of coefficients can still be very expensive.

A reproducible scalar implementation with rational inputs is

```python
from fractions import Fraction as F
def fast(b,M,d):
    b,M,d=map(F,(b,M,d))
    B=max(d,20*d/(7*(2+d)))
    c=(48*M/b)**2/B**3
    j=max(12,c.numerator.bit_length()-c.denominator.bit_length())
    if (c.denominator<<j)<=c.numerator:
        j+=1
    k=j.bit_length()
    N=-(-(j+3*k)//(2*B))
    assert N*d>=3 and N*B<=j+1 and c<1<<j and j+1<=1<<k
    return N
```

I checked the exact squared inequality above on the 36 combinations \(b\in\{1,2,3\}, M\in\{4,5,50\},\sigma\in\{1/2,1,3/4,1/3\}\) with the default \(\delta\) from cut99. The original cutoff and its immediate predecessor and successor were also checked against the original sufficient inequalities. The shorter integer calculation returns 2698 for the printed model. At \(\delta=10^{-500}\), \(b=1,M=4\), the new \(N\) has 504 decimal digits. The estimate is a sufficient condition and need not minimize the index.

## Theorem 82

### Regrouping the convolution

* **73–78.** Use the previously proved signs through \(1/4\), the cone argument on \([1/4,4/5]\), and the separate four-row argument on \([4/5,29/25]\). The tie-specific comparison can be removed without changing coverage. Use \(a_1=1,\ b_i=t_i/a_i,\ Q_i=1/c_i,\ D_i=[a^2]_i,\ A_i=[at]_i\) and \(G_i\) of §328. For \(n\ge17\), the reflected \(1,n-2\) terms in \(A_{n-1}\) imply
\[
 (b_1+L)a_{n-2}\le (Q_{n-1}-b_{n-1})a_{n-1}
 \le(\overline Q_{16}-L)a_{n-1}.
\]
As \((b_1-L)(b_1+L)>a_2(\overline Q_{16}-L)(L-b_2)\), the deficit at \(i=2\) in \(\sum_{i+j=n}(b_i-L)a_i a_j\) is absorbed at \(i=1\). This proves \(A_n\ge LD_n>0\) without assuming the current coefficient. The bound at \(n-1\) uses exponent 16, while the outer scalar tests use exponent 17.
* **80–86.** For a composition with \(m\) parts and \(j\) center slots the average over placements introduces \(e_j/\binom mj\). This cancels the reciprocal factorials of the two slot counts to give \(1/m!\) in \(d_{m,i}\) as in §328. For \(m\le8\), \(i\ge17\) forces one index at least 3. The symmetric polynomial is separately affine, so one slot uses the two endpoints \(L,U\), and the other \(m-1\) slots use the full outward bounds with only the number of lower endpoints relevant by symmetry. For \(m\ge3\), the contractions giving \([a^m]_i\le M^{m-2}D_i\) use only earlier indices, as one other positive slot remains. The normalized contribution is bounded using \(D_i/A_i\le1/L\), with zero in the hull since the true weight may be smaller. In the tail,
\[
 |d_{m,i}|\le
 \frac{\alpha^{m-2} 2^m e^\alpha(m+1+\alpha k_i)}{g_i m!}.
\]
After contraction the successive majorant ratio for \(m\ge9\) is at most \(2\alpha M(11/10)/10\). The series for \(S^{(j)}\) has coefficients \(1/(h!(h+j+1))\) when \(h\equiv j\bmod2\) and zero otherwise. The discarded terms from exponent 38 are bounded by the printed geometric majorant, also for odd \(j\). The finite remainder uses \(\eta_i t_i-a_i=G_i\) and \(A_i>0\).
* **90–94.** The sums of \(W,C\) against \(a_p a_q\) are \(A_i,G_i\). Solving \(Q_i a_i=t_i+A_i,\ \eta_i t_i=a_i+G_i\) gives precisely the displayed \(H,T\) after summation. For \(i=2,3\), using constants divided by \(D_i\) is correct including the two ordered pairs at 3. The split identity places no positivity requirement on the individual lifts.
* **96–106.** Direct elimination gives
\[
 (Q\eta-1)(t_n-Ba_n)=(Q-B)G_n+(1-B\eta)A_n.
\]
The contributions at orders four and above are \(E_{4,n} A_n\), so the displayed quadratic and cubic kernels have the correct weights. The two reflected choices at index one are distinct, and the replacement deletes the unsplittable index. Applying the lift replaces \(a_i\) by \(H\) and \(a_i b_i\) by \(T\), after summation. No division by an individual lift occurs. Cyclic relabeling acts by a bijection on ordered triples, including repetitions.
* **108.** First fix the true indices of the three parts and treat all repeated slopes or remainder values as independent occurrences. Each placement is separately affine in the three slots and in its inner and outer remainders. The inequality holds for a given size pattern if it holds at every vertex. Only **after** this step may one take separate minima over enlarged choices of the inner index in each placement. A minimum of affine expressions need not itself be affine. Every size pattern is included by the class minima and the \(17-j\) restriction. Lower positivity of the \(B=L\) row and upper positivity after negating the \(B=U\) row give \(La_n<t_n<Ua_n\). Subtraction yields \(a_n>0\), hence \(t_n>0\), followed by \(D_n\le A_n/L<(Q_n-L)a_n/L<M a_n\).
* **112–121.** The exact coefficient ratio for \(S'\) against \(bS\) in degree \(2j+1\) is \(1/(2j+3)\). The Taylor estimate from §331 uses the entire derivative tail. For \(\alpha M\le.7\) the second-order term is at most \(.7/2\) in the displayed bracket, with subsequent ratio at most \(.7/3\). With \(t\preceq a\), \(\chi\le\alpha\) and \(ah^2\preceq a+(2+M)a^2\), the linear and quadratic coefficients are bounded below by \(2-(3+2+2/3)/5=.8666\ldots\) and \(1-2(2+3.5)/15=.2666\ldots\). Both exceed the rounded lower bounds.

### Independent tie check

* **123–125.** The validated branch from §§294–295 and the [parameter recheck](Sheet-review96.md) has \(U=m+\sqrt D,\ V=l+k\sqrt D\), giving \(h=2(V-U),\ v=2(U+V)-2\). With \(D=G(1-w/\rho)\), a determinant \(x+B\sqrt D\) has \(u=-B\sqrt G\) in line 123. For \(b_n=|[w^n]\sqrt{1-w}|\), \(n\ge1\), the exact comparison is
\[
 \frac{\rho^n J_n}{b_n}=
 \frac{\rho^n(x_n-u_n)}{b_n}
 +\sum_{0\le j<n}\rho^j\frac{b_{n-j}}{b_n}u_j .
\]
The fixed-\(j\) ratio is a product of \(2h/(2h-3)\) over \(h=n-j+1,\ldots,n\), decreasing with \(n\). The recurrence and \(b_2=1/8\) give \(1/b_n\le4n^2\) by induction. For \(j\ge35\) the largest ratio is at \(n=j+1\), bounded by \(2(j+1)^2\le4j^2\). Since \(.93\,(36/35)^2<1\), the two norm tails together are charged by the stated factor. This argument is uniform in \(n\) and the rate on the tie cell. The interval at line 123 is precisely \([1.1375,1.1575]\) from §321.
* **[tie99.py](../computations/tie99.py), 6–25.** The pair norm is submultiplicative when \(\|D\|\le1\). Its second component corresponds to \(\sqrt D\). The arguments of the two entire functions are powers of \((\alpha h)^2\), with norms below \(16^j\). The tail ratio after \(j=43\) is at most \(16/(87\cdot88)<1/2\). The padding by one integer error unit in each component is sufficient at scale \(10^{32}\). The formula for the last term in \(J\) uses \(hS'(\alpha h)=(\cosh(\alpha h)-S(\alpha h))/\alpha\). The rootbound call includes the series error of the analytic square root.
* **26–40.** The expression \(2c_0-\|c\|\) is a uniform lower bound in the integer norm. The ratio update in line 31 agrees with the recurrence just proved. The absolute charges include omitted row errors through the tail method in [recheck96.py](../computations/recheck96.py), lines 70–73. The early coefficient test uses \(\rho^n J_n\) and the scaled analytic multiplier, without a division by a numerically small \(b_n\). This check depends on the real sheet selected in recheck96. The sign conclusion of 82 is independently covered by the four-row test.

### The upper interval and the degree-two exception

* **129–133.** At degree two \(D_2=1\), and \(D_2/a_2\) can indeed exceed \(3.9\). For \(1\le s<n,\ k\ge1\), the map increasing the first part of an ordered composition of \(s-1\) by one is injective. It increases its product by at least a factor \(1/4.4\), since \(a_{i-1}\le D_i\le4.4a_i\) for \(2\le i\le s\). Thus
\[
 [a^m-Ma^{m-1}]_n
 \le -M[a^{m-2}]_{n-1}+(1-M/4.4)[a^{m-2}]_{n-2}\le0,\qquad m\ge3.
\]
There is no need to use the bound at \(n\) to prove it. At the end of each step the ordinary \(M\) bound holds for \(D_n/a_n\) as in line 108.
* **135–141.** The normalized remainder has denominator \([a^3]_n\), which is strictly positive at \(n\ge17\). Apply the preceding contraction \(m-3\) times. At \(m=15\) the numerator \(\alpha^{13}M^{12}\) is bounded by \((\alpha M)^{12}\). For later terms the ratio is at most \(2\alpha M(17/16)/16<.22\alpha M\). The full slope cube handles compositions with all indices at most two, which are possible now. The finite derivative tail uses the actual bound \(\alpha<1/3\).
* **143–147.** For the first two rows the signed expression follows from the elimination identity at line 101. For the third and fourth the quadratic kernel sums to \(-BA_n\), and the rest to \(E_{3,n}A_n\) because the cubic now carries the entire order-four remainder normalized by the cubic product. This proves the two extra inequalities without taking the current remainder for granted.
* **149–164.** The weights \(w_{ij}\) obey \(w_{ij}+w_{ji}=2\). The reflected pair argument also covers \(i=j\ge3\), where both weights are one. For fixed \(i,j\) the added terms sum to the nonpositive correction in line 164 by induction at \(i<n\). Crucially the nonnegative multipliers depend only on the outer slot. For high \(j\), affine interpolation in its true slope must occur before taking the sum. For fixed sizes each added term remains separately affine because the inner \(H,T\) involve only the other two slots. Individual corrections may have either sign. A lower bound for the corrected sum consequently proves the same lower sign for the desired sum.
* **166–168.** The bound \(S-S_0\preceq a(S(5.4\alpha)-S_0)/4.4\) follows by the positive Taylor expansion and the safe bound \(a^2\preceq4.4a\). For \(\alpha\le.291\), \(5.4\alpha<1.6\). The series gives
\[
 S(1.6)-1\le\frac{1.6^2/6}{1-1.6^2/20}<.49 .
\]
This suffices for the stated .14. In the positive-degree Jacobian retain \(t^2 S\) and use \(th^2\preceq t+(2+4.4)at\). The linear coefficient is at least \(2-.42-8\alpha/3\ge.804\), and the negative mixed coefficient has modulus at most \(2(2+4.4)\alpha/3\le1.2416\). The chosen lower bound weakens these to .80 and 1.28. The quadratic coefficient is an ordered sum with kernel \(1+xy-.64(x+y)\), whose four vertex values are \(1,.36,.36,.72\). This proves strict signs. The slightly enlarged range \(\alpha\le .291\) is used in the stress test below.

## Program audit and attempts to falsify the inequalities

**Shared base.** [extend98.py](../computations/extend98.py), lines 13–58, computes the chord recurrence with \(y_1=1\) and without the \(\epsilon^{p_n}\) rescaling. Thus \(f=g_i=1\) and the divisor for \(n>1\) is \(A(1-z^{n-1})(1-rz^{n+1})\) in §314. The check \(k_u<0<k_v\), \(A>0\), \(-1<z<0\) precedes division. The two switch updates use the derivative convolution and the normalized exponential value at degree zero. The final rescaling divides \(2(V_i-U_i)\) by \(w^i\) with \(w=2(V_1-U_1)>0\), leaving \(b_i=-(V_i+U_i)/(V_i-U_i)\). The replacement \(a_1=1\) is exact. The caller temporarily replaces the module constants \(L,U,N\) for the base and restores them in a finally clause. The code uses shared mutable module constants. Parallelizing separate cells should use separate processes if these constants can differ.

The enclosing Taylor models in [jets97.py](../computations/jets97.py), lines 5–48, use a unit parameter in \([-1,1]\). A truncated product adds the omitted polynomial shifted by \(M\) and evaluated on the unit interval times an interval bounding the removed power. The inverse and square-root proposals use full residual enclosures divided by the actual nonzero denominator enclosure or a positive sum. This remains valid even if the nominal series proposal has nontrivial interval coefficients. The exponential uses the affine argument case only and a Lagrange bound for order \(M\). The model's degree cutoff \(M=53\) is independent of the cone constant denoted by the same letter. The powers and factorial quantities in the signed tests are enclosed using Arb objects and exact integers.

**Common code in [triple99.py](../computations/triple99.py) and [tiecone99.py](../computations/tiecone99.py).**

* **9–26.** The affine parameter covers the closed cell, and extrema use outward lower and upper endpoints. Base slopes from index three onward are checked by the temporary call to the older initial routine. The two special slopes and every base \(D_i\) from 2 through 16 are checked separately, using \(4.4\) only at degree two in the upper interval.
* **27–45.** The full parameter range is used in the outer scalars. The symmetric interval for \(z^i\) covers every high degree including both parities. The compensation bound uses \(Q(16)\). The hyperbolic derivative sums use exponent parity \(h\equiv j\bmod2\) and the correct factor \(h+j+1\). The denominators \(g\) and \(Q\eta-1\) are tested strictly positive. Their products are interpreted as joint interval enclosures, not as independent scalar equalities.
* **46–65.** The elementary symmetric recursion runs downwards in the slot index. In the lower interval \(E_4\) is saved before the \(m=3\) contribution, then \(E_3\) includes it. The scalar Arb addition creates the new sum. In the upper interval the full cube and the distinct \([a^3]_n\) normalization are used. The lower and upper limits for the inner \(E_3\) are those to be propagated at smaller degrees. The tail ratio, factorial, parity and hull checks match §346 or §347b respectively.
* **67–83.** The coefficients in the quadratic kernel are its constant, single-slot and two-slot terms, with the symmetry factor \(1/2\). The finite table uses the actual \(z^i\) at \(i=4,\ldots,16\) and bounds the exact remainder after the quadratic. The test \(A_i>0\) precedes division.
* **84–110.** For indices of class \(1,2,\ge3\), the exact first two slopes and the two high vertices give four options. When both inner sizes are small the sum is exact. Otherwise the possible finite sums start at the maximum of the class minima and the lower bound \(17-j\) if \(j\) is small. A large inner sum is also included whenever either inner size is at least three. The class marker 17 represents all such sums. The finite table for \(i=4\) covers the two small parts \(2+2\) and both \(1+3\) placements. In both programs the evaluation at \((0,0),(1,0),(1,1)\) recovers the three quadratic coefficients.
* **Lower program, 112–136.** All 16 sorted slope triples with at least one high option are tested for both rows and both endpoints of the order-four remainder. For each vertex the lower endpoints of all allowed inner choices are minimized separately in the three placements. Taking the minimum of the signed expression uses the correct sign also in the upper row. The weights at \(j=1\) double the contribution. The transcript minimum exceeds .02430 although the embedded assertion requires only .01.
* **Upper program, 112–154.** The integers in all four multiplier rows agree with the table in §347c. The integer weights are divided by 1000 after adding the slope corrections, with no extra sign on these corrections. The condition \(m\ge17\) restricts them to the high inner class. The last two rows replace the quadratic coefficients by \((0,-B/2,0)\). The signed outer term includes the entire order-four remainder enclosure. The transcript minima in row order exceed \(.04580,.00295,.00142,.01250\). The embedded assertion requires .001.

### Challenges and independent reruns

I verified the recorded 246 hashes for edition 99 and matched the audited sources in the new working directory against their predecessors. All four printed transcripts for cut99, tie99, triple99 and tiecone99 replayed line for line.

I then increased the Taylor cutoff to 71 with 410 bits and halved each rate cell. The 110 lower cells gave a minimum above .03970. The 180 upper cells gave the four minima above \(.05260,.00634,.00189,.01284\). These use the same proof algorithm with a finer partition. They check robustness to precision and subdivision.

```python
from flint import ctx
import jets97, triple99, tiecone99

ctx.prec = 410
jets97.M = ctx.cap = 71
print(min(triple99.certify(i,i+1,200)[0] for i in range(50,160)))
rows = [tiecone99.certify(i,i+2,1000) for i in range(800,1160,2)]
print([min(z) for z in zip(*rows)])
```

In a fresh default-precision process I made two in-memory negative controls on the cell \([1.156,1.160]\). Removing the added inequalities in lines 132–133 drove the upper-slope and lower-remainder lower bounds to about \(-.037913,-.004382\). Increasing the compression constant to 4.4 throughout gave about \(-.007786,-.001463\) in the same rows. At the exact rate 1.16 the base enclosure of \(D_2/a_2\) lies between 4.37263 and 4.37264. Thus the unmodified uniform \(3.9\) statement really is false at degree two. The negative margins in the variants only show failure of those sufficient tests.

### Small extension and a barrier to repeating the same computation

The four additional closed cells \([i/1000,(i+1)/1000]\) for \(1160\le i\le1163\) pass the unmodified upper certificate. The four minima exceed \(.05510,.00679,.00174,.01241\) at default precision. Since \(\alpha\le .291\), the Jacobian estimate above remains valid. Thus the same argument certifies the signs and consequences of Theorem 82 up to \(1.164=291/250\). This supplementary extension does not change the numbered theorem.

```python
import tiecone99
from jets97 import D, need
rows = [tiecone99.certify(i,i+1,1000) for i in range(1160,1164)]
for row, bound in zip(zip(*rows), (5510,679,174,1241)):
    need(min(row) > D(bound)/100000)
```

At \(\lambda=1.165\), the enforced base inequality \(b_4>.47\) is false, with \( .46994<b_4<.46995\). It can be inspected by setting the temporary lower slope to .4 in the finite base only, evaluating at that point and bounding \(b_4\) directly. Further mesh refinement cannot preserve the identical slope interval through this value. This failure is in the inductive invariant, while the coefficient itself is positive. The conclusions of Theorem 82 are unaffected.
