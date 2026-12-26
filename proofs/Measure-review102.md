# Theorem 89, the weighted measure argument and a larger initial interval

Proof review for edition 102. The references below are to edition 101 and count blank lines. G denotes [Grid-review101.md](Grid-review101.md), N denotes [Grid-review100.md](Grid-review100.md), W denotes [Weak101.md](Weak101.md), S denotes [Shift101.md](Shift101.md), and T denotes [Effective101.tex](../paper/Effective101.tex). The supporting scalar calculations use [drift99.py](../computations/drift99.py). I found no invalidating gap in Theorem 89 under the prior hypotheses. The discrete odd quadrature needs cancellation before taking absolute values. Part I strengthens the starting bounds, independently of the Fourier and fold arguments. Part II audits the displacement estimates with their original constants.

## I. Stronger initial block

**Claim.** For \(0<\lambda_c-\lambda\le10^{-35}\), the bounds of G 14–18 hold. For \(0<s_n=\epsilon n/2\le\delta_0=10^{-20}\), both normalized pairs for \(a,t\) have modulus at most 3, and the normalized limiting pair is holomorphic and bounded by 3 through \(|s|\le10^{-19}\). In the notation of G 7–12, 51–57, with \(L_h=1+\log(2h)\), the stronger estimate for these pairs is
\[
 |V_n^\epsilon-V_i(s_n)-\epsilon d_n|\le 10^{81}\epsilon s_n L_h,\qquad
 |V_n^\epsilon-V_i(s_n)|\le10^{81}\epsilon\log(e/\epsilon).
\]
Every positive-degree grid coefficient of \(a,t,J,-X\) in this range is positive. The original tilted grid values and the limiting pair \(U_i\) have modulus at most \(10/\sqrt{s}\) on this block, with \(s\) taken on the grid in the first case, and \(|U_i'(s)|\le100/s^{3/2}\) for \(0<s\le\delta_0\). These estimates alone do not transport the profiles to the fold.

### 1. Normalization and first jets

**G 7–12, 34–49.** In each parity use \(h=m+q_i,\ q_i=1-i/2,\ i=n\bmod 2\), \(L(s)=s^{\rho s}\), \(l^2=1/(2W)\). The leading scalar weights for the tilted profiles before removing \(L(s)\) are
\[
 b_n^\epsilon=l^{2q_i}\epsilon^{q_i-1}(q_i)_m/m!,\qquad
 b_i(s)=l^{2q_i}s^{q_i-1}/\Gamma(q_i).
\]
Their odd ratio is \(\sqrt h\,\Gamma(m+1/2)/\Gamma(m+1)\). Gamma log convexity bounds it between 1 and \(\sqrt{1+1/(2m)}\) for \(m\ge1\). At \(m=0\) it equals \(\sqrt{\pi/2}\), so the leading singularity cannot be replaced by density samples at every node with uniformly small relative error. The even ratio is one. Each binary product contributes a factor \(\epsilon\), since each parity has spacing \(\epsilon\).

For arity \(k\), let the slot parameters be \(u_j\in\{1/2,1\}\) with sum \(Q=q_i+d\). Summing their rising factorial weights gives \((Q)_{m-d}/(m-d)!\) when \(m\ge d\), and zero otherwise. Thus the normalized grid product has prefactor
\[
 l^{2d}\frac{\Gamma(q_i)}{\Gamma(Q)}\prod_{\nu=0}^{d-1}(s-\epsilon(q_i+\nu)).
\]
Its average is of \(\exp(\rho s\sum Y_j\log Y_j)\prod V_j(sY_j)\), with \(Y_j=(N_j+u_j)/h\), where the counts are multinomial with \(m-d\) trials conditional on Dirichlet probabilities \(U\) of parameters \(u_j\). This follows by integrating monomials against the Dirichlet law. In the limit take \(Y=U\) and polynomial \(s^d\). At the first even node the odd-pair tilt is \(2^{-\rho\epsilon}\). Dropping this factor would change the jet. The entire normalized product \({\cal P}\) is associative by cancellation of the intermediate normalization, with mesh \((sY_j)/(hY_j)=s/h\) in every slot.

**G 51–57.** After the odd center division by \(s-\epsilon/2\) for \(m\ge1\), the triangular equations are regular at fixed index. For \(n=1\) set \(P=\exp[-s(\rho\log h+b)],\ A=c(z)P\) directly. The continuum center jets are \(1-\rho\psi(3/2)s\) and \(\kappa+(K_1-\kappa\rho\psi(2))s\), with width jets \(A_*P+A_1s\) and \(B_1s\). The factor 2 in the odd linear term comes from \(\Gamma(1/2)/\Gamma(3/2)\). In the fixed-degree formulas of §§348–351, the identities
\[
 \psi(h+1)-\psi(3/2)=2H_{2m+1}-H_m-2,\qquad
 \psi(h+1)-\psi(2)=H_h-1
\]
apply in odd and even degrees respectively. Subtracting the tilt \(h(\rho\log h+b)\) from the mesh derivative, then subtracting the limiting derivative times \(h\), gives
\[
 E(h)=h(\psi(h+1)-\log h),\quad
 d^P=\rho E(h)-b/2,\quad d^A=A_*d^P+A_0-A_1/2,\quad
 d^K=\kappa(\rho E(h)-b)+K_0,\quad d^B=0 .
\]
For instance, the terms \(bm,b(h-1)\) leave \(-b/2,-b\). The two secants of \(\log\Gamma\) at \(h+1\) give \(0\le E(h)\le h\log(1+1/h)\le1\). By the constants of drift99, \(|d_n|\le10\). These identities include both first nodes. They imply a double zero for the corrected residual after all child inputs are inserted with the common mesh.

**G 59–65.** I retain the direct \(r_m/(m+1)\) in the older critical marginal proof. For a forcing supported only at \(m\), all previously accumulated terms in that proof vanish. The specific direct contribution is at most \(C\epsilon m W_{m-1}+C\epsilon^2\), absorbable on a sufficiently short block. The proof below bypasses this iteration and needs no quantitative annulus estimate.

### 2. Scalar estimates on larger complex disks

**G 69–81.** Write \(r=e^{-4\alpha},\ \chi=\tanh\alpha,\ S=\sinh(\alpha)/\alpha\), and use \(k_0=4/(1-rx)-2-\chi\) for the scalar called \(k\) in §322. Set
\[
 g=S-k_0 S',\quad p=k_0 S-S',\quad c=(1-x)/(2(1+x)+\chi(1-x)),\quad G=p/g-c.
\]
On the complex polydisks of radius \(10^{-4}\) at \((\alpha_c,\pm1)\), \(|r|<.023,\ |1-rx|>.97\), the denominator of \(c\) has modulus above 1.4, and
\[
 |S|<1.2,\quad |S'|<.4,\quad |S^{(j)}|<3,\quad
 |k_0|<1.4,\quad |g|>.65 .
\]
Indeed the center values of \(S,S'\) lie in \((1.159,1.161),(.349,.350)\), the two \(k_0\)'s in \((1.17,1.35)\), and both \(g\)'s exceed .689. The integral for \(S\) bounds every derivative by 3. Using \(\chi'=1-\chi^2\) gives \(|\chi'|<2,\ |\chi''|<3\) there by the hyperbolic formulas. Thus \(|\partial_\alpha k_0|<3,\ |\partial_\alpha^2 k_0|<6,\ |\partial_x k_0|<.1\), sufficient also for the stated variations. Direct differentiation in \(\alpha\) now bounds \((|g'|,|g''|)\) by \((6,28)\), \((|p|,|p'|,|p''|)\) by \((2.1,8,17)\), and \((|c|,|c'|,|c''|)\) by \((1.5,5,100)\). Consequently \(|G_\alpha|<50,\ |G_{\alpha\alpha}|<2000\) and
\[
 D=G_x=\frac{4r(S^2-S'^2)}{(1-rx)^2g^2}+\frac4{(2(1+x)+\chi(1-x))^2},\qquad |D|<3.
\]
On the half polydisks each first partial of \(D\) is bounded by 60000 by Cauchy.

At the centers \(D_->1.99,\ G_+>1.75,\ G_{\alpha,-}>.8\). For \(|\epsilon|\le10^{-5}\), \(z=-\sqrt{1-\epsilon}\) satisfies \(|z+1|\le.51|\epsilon|\). On \(|\alpha-\alpha_c|=5\cdot10^{-5}\) the shift and quadratic remainder cost at most \(3\cdot .51\cdot10^{-5}+1000(5\cdot10^{-5})^2<.8\cdot5\cdot10^{-5}\). Rouché gives a unique simple analytic solution of \(G(\alpha,z)=0\) inside. Schwarz gives \(|\alpha-\alpha_c|\le5|\epsilon|\), and Cauchy gives remainder \(\le10^6|\epsilon|^2\) after the linear term for \(|\epsilon|\le10^{-6}\). The slope is \(-D_-/(2G_{\alpha,-})\in(-1.3,-1.2)\). Conjugation gives reality, the intermediate value theorem covers the asserted gaps, and \(D>0\) on the real segment \([-1,0]\) by §324 identifies the branch. Hence
\[
 (\lambda_c-\lambda)/10<\epsilon<\lambda_c-\lambda,\qquad |\alpha-\alpha_c|<3\epsilon .
\]

Use \(r_*=10^{-6}\) for the scalar disk in \(s\), with \(\epsilon=s/h\). The delay \(x=(-1)^i(1-s/h)^h\) is within \(2|s|\) of its endpoint by the log expansion. In odd degree \(m\ge1\), \(G/(s-\epsilon/2)\) is the average of \(D\) along \([z,x]\) times \(\sqrt{1-\epsilon}\int_0^1(1-t\epsilon)^{m-1}dt\). This last factor is within \(10|s|\) of one by the binomial bound, also at \(m=1\). The average varies from \(D_-\) by at most \(60000\cdot12r_*=.72\), and \(G\) on the even disk varies from \(G_+\) by at most \(506r_*\). Both inverse multipliers thus have modulus below one, including the continuum case.

### 3. The signed map and exact cancellation

**G 85–109, N 74–84.** Set \(C=A-A_*P,\ R=K-\kappa{\cal P}(P,P)\). First reconstruct \(A,K\) from the input \((P,C,B,R)\), then compute the center outputs \(P',K'\) by §322. The remaining signed outputs are
\[
 C'=(c_--A_*)P'+c_-{\cal P}(a,t)_1,\qquad
 B'=c_+(K'+{\cal P}(a,t)_0),\qquad R'=K'-\kappa{\cal P}(P,P).
\]
The last product uses **input** odd centers. The prescribed first index has no input dependence.

Freeze all signed inputs within .1 of \(H_0=(1,0,0,0)\) in sup norm. On the scalar disk \(|A|<1.6,\ |K|<.22\), by \(A_*<1.35,\ \kappa<.091\) and the odd-pair tilt bound \(2^{2r_*}\). In a product of arity \(k\) the entropy modulus is at most \(k\), below 2 for \(k=2,3\). The normalized prefactor after odd division is bounded by 6 since \(l^2<3,\ \Gamma(q_i)/\Gamma(q_i+d)\le2\), with remaining factors of modulus at most \(r_*\). For \(k\ge4\) it is at most \(18r_*\), since at least one such factor remains. The coefficient bound \(10(k+4)/(j!\ell!)\) follows from §322 including the \(c\) term. Summing over the two parities and coordinates with slots of modulus at most 1.6 costs \(6.4^k/k!\). Each center is bounded by
\[
 120\sum_{k=2}^3(k+4)6.4^k/k!
 +180r_*\sum_{k\ge4}k(k+4)6.4^k/k!<52000 .
\]
The width products cost below 100 and \(|c_--A_*|,|c_+|<.001\), giving \(\|T_s\|_\infty<10^5\) for the signed map. For the normalized positive-degree \(J\), use §353 and the integral for \(S\) as in G 109, giving \(10^4(k+1)^2/(j!\ell!)\). The undivided prefactor for \(k\ge3\) is at most \(6r_*\). Thus \(J\) is bounded by
\[
 2\cdot10^4\sum_{k=1}^2(k+1)^2 6.4^k/k!
 +6r_*\cdot10^4\sum_{k\ge3} k(k+1)^2 6.4^k/k!<10^7 .
\]
All series bounds here follow by expansion in falling factorials.

At \(s=0\), \(H_0\) is fixed. The width outputs vanish identically and the derivative of \(R'\) in \(P\) vanishes by \(Q_{2,+}=G_+\kappa\). The \(P'\) derivative in \(P\) is the sum over the three odd slots in the cubic probability average, since \(Q_{3,-}=D_-W\) and \(2l^2 W=1\). For general signed directions it matters which slots have the same marginal law.

* In the \(C\) derivative of \(P'\), every occurrence is in an odd slot. A term involving \(K\) at the base input resolves it as \(\kappa{\cal P}(P,P)\). By associativity all such contributions average the varying \(C\) against the same odd marginal of three odd slots. Thus their scalar coefficients can be added before taking the absolute value.
* In the \(B\) or \(R\) derivative of \(P'\), every occurrence is in an even slot paired with a single odd slot. The same addition is valid separately for each direction. In the \(C\) derivative of \(R'\), every occurrence is in an odd pair. No comparison of two different marginal laws is used.

The scalar gains are therefore the absolute values of
\[
 (Q_{3,A},Q_{3,B},Q_{3,K})_-/(D_-W),\qquad Q_{2,A,+}/G_+
\]
at \((A_*,0,\kappa)\), since \(2l^2\) is the prefactor for every odd \(d=1\) contribution after division. They are below \(6,9,1,2\) respectively. The signed values are \(5.34514,8.93471,-.88414,1.30124\) within .00001. The following reproduces the enclosures using the scalar definitions in drift99, with no truncation of a nonzero argument.
```python
from pathlib import Path
exec(Path("drift99.py").read_text().split("print('PASS critical")[0])
print([i.str(15) for i in (D, V, A, K, W, ad)])
for x,n in [(-1,3),(1,2)]:
    _,g1,d1,Q = data(a,B(x))
    for j in range(3):
        z = [A,B(0),K]
        z[j] = z[j] + u
        print((Q(n,*z)[1]/(d1*W if n == 3 else g1)).str(15))
```

If the signed inputs differ from \(H_0\) by at most \(10^3|s|\) on \(|s|\le10^{-19}\), then
\[
 \|D T_s-D T_0(H_0)\|\le10^{13}|s|.
\]
Here \(D\) designates the input derivative. Use Cauchy in a scalar disk of radius \(r_*\) and a directional disk of radius .04 at frozen inputs for the scalar change. Use two input directions each of radius .04 along the straight path of inputs for the change in base point. The combined bound is
\[
 \frac{10^5}{.04}\frac{|s|}{r_*-|s|}
 +\frac{10^5}{.04^2}10^3|s|.
\]
Both directions fit inside the .1 ball. These estimates hold for arrays with arbitrarily many slots.

Take the signed first jets \(H\) from part 1, with slopes below 100 by those formulas and \(|\rho\sum Y_j\log Y_j|\le2\log2\) for the odd pair. The map preserves the jets by fixed-index triangularity and the limiting equations of §353. Inserting the jets on \(|s|\le r_*\) stays within .1 of \(H_0\), so the double zero gives \(\|T_s H-H\|\le 2\cdot10^{17}|s|^2\). Use component weights \((1,.001,.001,.01)\) and divide differences by these weights and by \(|s|^2\). A ball of radius \(10^{21}\) about the jets lies within \(10^3|s|\) of \(H_0\) on \(|s|\le10^{-19}\). For the cubic, \(\mathbb E Y=1/3,\ \operatorname{Var}(Y)=(4/45)(m-1)/h\) on the grid by conditional variance, with limiting variance \(4/45\). Thus \(3\mathbb EY^2\le3/5\). The other first-row gains total at most \(.006+.009+.01=.025\), and the \(R\) row costs at most .2. The perturbation costs at most \(10^{16}|s|\le.001\). Hence contraction is below .63 and the weighted jet residual at most \(2\cdot10^{20}\), proving invariance. Use the analytic fixed point and §361 for the limit, and triangular induction at arguments \(sY_j\) on the grid.

Restoring \(A,K\) gives the claimed bound 3. The original tilted bounds follow from \(L(s)\le1\) and the weight ratio in part 1. For the derivative of a limiting normalized coordinate \(Z\), Cauchy gives \(s|Z'|\le1/3\) for \(s\le\delta_0\). The derivative of \(s^{q_i-1}L(s)\) adds the factor \(q_i-1+\rho s(1+\log s)\) after logarithmic differentiation, giving the claimed bound for \(U_i'\). Both centers are positive by proximity to \(1,\kappa\). By §359 the two normalized leading \(J\) values \([\xi]J^0/l,\ [\xi^2]J^0/l^2\) exceed .001. Applying the same scalar and directional Cauchy bounds to \(J\) itself bounds its change by \(10^{14}|s|\) through \(\delta_0\). Hence its signs hold also at the first nodes. The hat and chord equations of §308 give the positive-degree signs of \(a,-X\) by induction.

### 4. Consistency and propagation

**G 113–129.** Use ordinary corrected samples \(V_i(s_n)+\epsilon d_n\) and form their signed coordinates with the grid product. They stay within \(10^3|s|\) of \(H_0\) for \(|s|\le\delta_0\). Indeed the signed jet remainder there costs at most \(10|s|\), each ordinary correction at most \(20|s|\), and reconstructing and re-subtracting the pair uses probability averages with entropy change at most \(3|s|\). More directly the limiting ordinary slopes from part 1 are below 10. Thus \(|P-1|\le40|s|\) after correction and inserting either pair of odd centers changes its unscaled product from 1 by less than \(100|s|\).

The raw residual of these signed coordinates is at most \(10^{32}/h\) throughout this disk. Here are details rechecking the numerical allowances upon enlargement.

1. On the tenfold larger limiting disk the ordinary coordinates are bounded by 3. Their first two derivatives with respect to the fractions in \(V_j(sy_j)\) are bounded by 4 on the working disk by Cauchy. The gradient of the integrand from part 1 costs \(10^3k4^k(1+|\log y_j|)\), the Hessian \(10^3k4^k/\sqrt{y_i y_j}\), by \(\sqrt y|\log y|\le1\) and the diagonal entropy derivative \(2|s|/y\). Expand first at the conditional mean \(z_j=\mathbb E(Y_j\mid U)\), using \(\operatorname{Var}(Y_j\mid U)\le z_j/h\). The linear term integrates to zero. On the segment to \(Y\), the lower bound \((1-t)z_j\) cancels the Taylor weight \(1-t\) in the Hessian estimate by conditional Cauchy–Schwarz. The cost is at most \(10^3k^3 4^k/h\). The other segment from \(U\) to \(z\) uses \(|z_j-U_j|\le2k/h\), integrated log bound \(1+|\log U_j|\), and \(\mathbb E|\log U_j|=\psi(Q)-\psi(u_j)\le3k\). Including corrections by telescoping the bounded slots gives at most \(10^6 k^4 4^k/h\) overall.
2. The prefactor relative difference is at most \(d(d+1)/h\) by summing the removed fractions, including the absent case \(m<d\). In an odd row remove the first factor **before** comparing. The delay error is at most \(4|s|^2/h\) by the log expansion, and the parameter error at most \(5|s|/h\). The odd average of \(D\) changes by at most \(60000(6|s|+4|s|^2)/h\), comparing the two segments linearly. The other integral factor changes by at most \(20|s|/h\) by \(|\log(1-u)+u|\le2|u|^2\). This leaves ample allowance of \(1/h\) for each inverse, \(c\), and each coefficient in units of its displayed majorant, the last by Cauchy on the parameter polydisks.
3. Compare the ordinary center equations. The product in \(R'\) cancels identically with the one used to construct the corrected signed output. Include the center residual multiplied by \(c_\pm\) in the width estimates. The \(n=1\) formula is direct. Including parity sums and all additions, the majorant of G 119–123 remains
\[
 \frac{10^{15}}h\sum_{k\ge1}(k+1)^6 16^k/k! <10^{32}/h .
\]
The signed residual has the double zero of part 1, including the first index. The maximum modulus principle applied to the quotient by \(s^2\) gives the bound \(10^{72}|s|^2/h\) through the same radius \(10^{-20}\).

**G 131–156.** On the real block take
\[
 a=10^{18},\qquad q_h=L_h^{-1}+as,\qquad E_h=s^2 L_h e^{as}/h .
\]
Here \(q_h\) is a comparison weight, distinct from the parity parameter. Inductively bound signed discrepancies from the corrected samples by \(10^{79}E_h\) times \((1,.001q_h,.001q_h,.01q_h)\). For any child fraction \(y\), including nested ones,
\[
 E_{hy}/E_h=y(1+\log y/L_h)e^{-as(1-y)}\le y,\qquad
 E_{hy}q_{hy}\le y E_hq_h.
\]
Every child half-index is at least \(1/2\). In the pure cubic, the cost is at most \(1-q_h/10\), since for \(u=-\log Y/L_h,\ v=as(1-Y)\) in \([0,1]\) one has \(1-(1-u)e^{-v}\ge(u+v/2)/2\), \(-\log Y\ge1-Y\), and \(3\mathbb E Y(1-Y)\ge2/5\). This holds also for the first cubic. The remaining first-row costs are \(\le.025q_h\) and the \(R\) row costs \(\le.2\). The perturbation costs at most \(10^{13}s\le10^{-5}q_h\) in the first row and \(10^{16}s/q_h\le.01\) elsewhere. Residual costs are \(\le10^{-7}/L_h\) and \(\le10^{-4}/(q_h L_h)\) respectively, closing the induction, including \(n=1\) where only the residual enters. Reconstructing \(A,K\) costs below a factor 10 by the child bounds. Since \(e^{as}<2,\ L_h\le\log(e/\epsilon)\), and \(|d_n|\le10\), both estimates of the claim follow.

## II. Displacement and the squared logarithm

For this part retain the original \(\delta=10^{-100}, B=10^{260}, b_{\rm wt}=B/2,\ 0<\epsilon\le10^{-100000}\) of [Effective101.md](Effective101.md) (E). Write \(\eta=-\log(1-\epsilon),\ d=\eta/\epsilon,\ S_n=d s_n,\ L=\log(e/\epsilon)\). Thus \(1\le d\le1+2\epsilon\). The two characters are the parity sum and difference. The profiles here are the positive-degree terms, with scalar constants removed.

### 5. Weighted discrepancy

**T 158–178, W 1–21.** Weight the vector grid masses \(u_n=\epsilon(\widehat a_n,\widehat t_n)\) at \(S_n\), and densities \(U_i(s)\), by \(e^{-Bs}\) at their respective locations. Both scalar coordinate measures have total variation at most \(10^{-123}\) by E 33–43, since \(B\ge b_{\rm wt}\). The tests are complex with modulus at most one and Lipschitz constant \(\delta^{-2}\) on each parity separately. Translating in the additive half-line preserves both bounds, and parity translation only swaps the two tests. Integrating the estimate for translates against the total variation of the second measure gives
\[
 \|\sigma*\tau\|_*\le\|\sigma\|_*\|\tau\|_{\rm TV}.
\]
A scalar multiplier \(p\) costs at most \(\sup|p|+\delta^2\max_i\operatorname{Lip}p_i\) by the product rule for differences. The vector convention takes the maximum of the two coordinate norms. In particular a matrix of entrywise multiplier cost \(C\) costs at most \(2C\).

A sharp cutoff at an interior point fails this test. Two opposite unit atoms of the same parity on opposite sides, distance \(r\) apart, have norm at most \(r/\delta^2\), while retaining only one gives norm 1. This explains the linear taper on \([\delta/2,\delta]\). Total variation convergence itself cannot be used because the grid and continuous measures are mutually singular.

**T 180–188, W 23–36.** For the bare even rule \(\eta\) at \(\eta m,\ m\ge1\), the discrepancy through \(s\) is \(\eta\lfloor s/\eta\rfloor-s\) and has modulus at most \(\eta\). For the odd rule \(\sqrt{\eta}\,C_j\) at \(\eta(j+1/2),\ j\ge0\), \(C_j=(1/2)_j/j!\). The increment of \(2m C_m\) is \(C_m\). With \(m\ge1\) odd points through \(s\), put \(v=s/\eta\), so \(m-1/2\le v<m+1/2\). Wallis gives
\[
 0\le2\sqrt{m/\pi}-2m C_m
 \le 2\sqrt{m/\pi}\big(1-(1+1/(2m))^{-1/2}\big)
 \le(2\sqrt{\pi m})^{-1}.
\]
Also \(|\sqrt m-\sqrt v|\le 1/(2\sqrt m)\). Combining, the cumulative error against \(1/\sqrt{\pi s}\) is at most \(3\sqrt{\eta/m}\le20\eta/\sqrt{s+\eta}\). With no odd point, the primitive is \(-2\sqrt{s/\pi}\), obeying the same bound. This includes either limit at a jump. Immediately before the first point, the absolute discrepancy approaches \(\sqrt{2\eta/\pi}\), so a uniform \(O(\eta)\) primitive would be false. Integrability in \(s\) is the key.

**T 184–188, W 38–50.** In the two parity orders even and odd the masses before the damping are exactly the bare quadrature weights times \(d^{-1}l^2\) and \(d^{-1/2}l\), respectively, times \(s_n^{\rho s_n}Z_n^\epsilon\). Here \(Z_i\) denotes the ordinary normalized pair. The test, damping and taper are already at \(S_n\). Replacing \(d^{-q_i}\) by one costs at most \(2\epsilon\) relatively to the new factor. Replacing the normalized coordinate costs at most \(10^{300}\epsilon L\) by G, or \(10^{81}\epsilon L\) by Part I. Replacing \(s_n\) by \(S_n\) in the normalized tilted function uses
\[
 |(s^{\rho s}Z_i(s))'|\le10^{100}(1+|\log s|),\qquad
 S_n-s_n\le2\epsilon s_n.
\]
This follows from the analytic radius of G or Part I. The product \(s_n(1+|\log s_n|)\) is bounded by one through \(\delta\), and the two bare masses there sum to less than one by the preceding primitive bounds. Thus the replacement cost is below \(10^{310}\epsilon L\), including \(n=1\).

The remaining multiplier on the two rules is the product of the test, taper, \(e^{-Bs}\), \(l^{2q_i}\), and \(s^{\rho s} Z_i(s)\). It is absolutely continuous through zero by the integrable derivative bound. Its derivative is at most \(10^{270}(1+|\log s|)\) almost everywhere, since the other derivatives cost \(\delta^{-2},2/\delta,B\). The endpoint terms vanish by the zero initial primitive and the zero terminal multiplier. Integrating by parts, one may replace \(1/\sqrt{s+\eta}\) by \(1/\sqrt s\), and \(\int_0^1 s^{-1/2}(1+|\log s|)\,ds=2+4=6\). The total quadrature cost is at most \(21\cdot 6\cdot10^{270}\eta<10^{275}\eta\). This proves W2 with room to spare. Absolute comparison against singular density samples before taking primitives would lose this order.

### 6. Absorption and motion of the fold

**T 190–194, W 52–73.** Both measures obey the same form of the convolution equation at their own rates. Indeed \(S_{n_1+n_2}=S_{n_1}+S_{n_2}\) makes the damping multiplicative, and \(z^n=(-1)^n e^{-S_n}\) gives the common delay multiplier \(x=(-1)^i e^{-s}\). Multiplication by \(1-\psi\) acts on the **output** of each entire nonlinearity. The exceptional first odd point is below \(\delta/2\), where the matrix multiplier is zero. The same holds near the continuum singular endpoint.

The determinant estimate E 35 with \(\delta/2\) gives \(\|M^{-1}\|\le10^{109}\). Since \(\|M_s\|\le10^8\), differentiation gives \(\|(M^{-1})'\|\le10^{226}\). The full multiplier cost, with both coordinates, is at most
\[
 2\big(10^{109}+\delta^2(10^{226}+2\cdot10^{109}/\delta)\big)<10^{110}.
\]
The pieces join continuously at both corners, giving a global Lipschitz bound. The resolvent identity bounds the sup norm of the difference at the two rates by \(10^{218}\cdot10^{10}\epsilon<10^{230}\epsilon\). It applies to a forcing already bounded in total variation, so its derivative need not be compared.

For a nonlinear monomial of degree \(k\) the difference at fixed rate has star norm bounded by \(k(10^{-123})^{k-1}D_*\), with \(D_*=\|\nu^\epsilon-\nu\|_*\). In particular the other slots remain in total variation. The scalar multiplier \(x\) costs at most two. The coefficient majorants \(10^6(k+1)\) per map and coordinate in E 33 give a total fixed-rate bound \(10^{10}10^{-123}D_*\) after summing \(k\ge2\). The braces have total variation below one. Cauchy in the .01 parameter disk and \(|\alpha-\alpha_c|\le3\epsilon\) give total variation cost below \(10^{12}\epsilon\) for changing rates alone. Combining the multiplier difference and the fixed multiplier acting on this last difference costs below \(10^{231}\epsilon\). Thus
\[
 D_*\le10^{450}\epsilon L+10^{231}\epsilon+10^{-3}D_*,
 \qquad D_*<10^{451}\epsilon L.
\]
There is no completeness assumption on the star norm, since E 37–43 already supplies the measures.

**T 196, W 75–79.** At \(B\le\Re y\le B+30,\ |\Im y|\le30\), the two character tests \(e^{-(y-B)s}(\pm1)^i\) have modulus at most one and Lipschitz constant at most 60. At general heights a valid additional multiplier would be \(\max(1,\delta^2(30+|\Im y|))\). Only bounded heights are needed for the movement estimate. Using E (5) on this strip, the frame and physical conversion give a total error at most
\[
 3(10^{10}10^{451}\epsilon L+10^{14}(B+1)\epsilon)\,10^{3140}
 <10^{3700}\epsilon L=:D_0 .
\]
This is inside all trial balls by monotonicity of \(\epsilon L\). The regular chart bound of [Axis-review101.md](Axis-review101.md), Part IV, costs \(10^{6j}\) for \(j\le23\). By [Fold-review101.md](Fold-review101.md), Part II, each of five inputs costs at most \(10^{10}\) in fixed collar coordinates. Thus the value discrepancy is bounded by \(5\cdot10^{148}D_0\). Taking minima on the same real interval is 1-Lipschitz in sup norm. The stationary value has slope bounded away from zero by .098. Consequently the rescaled fold changes by at most \(10^{151}D_0\). Applying the implicit function theorem directly to the colliding roots would not justify a Lipschitz bound there. Returning to \(s_n\) gives \(\omega_\epsilon=d\widetilde\omega_\epsilon\), with error bounded by \(d\,10^{151}D_0+2\epsilon|\omega|<10^{4000}\epsilon L\).

**T 158–171, 196, W 81–88.** Put \(A_\epsilon=\rho\log(1/\epsilon)+b+\omega\), where \(b=\gamma_0-\gamma/2\) is the fixed tilt. By [§379](../paper/Discrete100.tex), the logarithm of the normalized radius equals \(-\epsilon(A_\epsilon+\omega_\epsilon-\omega)/2\). The displacement therefore costs \(O(\epsilon^2 L)\) in this logarithm. In the exponential, the cubic remainder is \(O(\epsilon^3 L^3)=o(\epsilon^2 L)\). Thus the linear term is \(-\epsilon A_\epsilon/2\) and the quadratic term \(+\epsilon^2 A_\epsilon^2/8\) determines the squared-log coefficient \(\rho^2/8\). The coefficient of the single logarithm at second order is still undetermined. Replacement by \(e^{\omega s}\) in the equivalent follows on moving orders with \(s\epsilon L\to0\), from \(|e^z-1|\le |z|e^{|z|}\). The full unrestricted equivalent keeps its moving exponent.

### 7. Independent check via the weaker direct quadrature estimate

**S 1–37.** The second argument uses bounded heights and \(N=2\lceil10^{260}L\rceil\). The tails beyond \(\delta\) are bounded by E (1) times \(e^{-(N-B/2)\delta}\), below \(10^{-5}\epsilon^2\). Extending the removed leading terms to the whole half-line has the same bound by decreasing real majorants. For \(w=l(A_*,1)\) the odd binomial series and gamma integral give
\[
 w\sqrt\epsilon\, e^{-\eta y/2}(1-e^{-\eta y})^{-1/2}
 =w\sqrt{\epsilon/(e^{\eta y}-1)},\qquad w y^{-1/2}
\]
on the strip, with roots continued from the positive real axis. Both signs reverse in the odd part of the minus character. Since \(|\eta y|<.01\), the exponential series bounds \(|(e^u-1)/u-1|\le |u|\) at \(u=\eta y\), and the inverse square root differs from one by at most \(3|u|\). Combining with \(d^{-1/2}\) gives \(100\epsilon\sqrt{N+31}\) for the leading mismatch. The half-step exponential is essential in this identity.

**S 39–45.** After subtraction, \(D_1(s)=s^{\rho s}Z_1(s)-Z_1(0)\) obeys \(|D_1(s)|\le10^{101}s(1+|\log s|)\), by integration from zero. The replacement cost of normalized factors is as in part 5. The odd weight changes by at most \(30\epsilon/S_n\) relatively, using the exact \(m=0\) ratio separately, and the even weight by at most \(2\epsilon\). Multiplication by \(D_1\) removes the nonintegrable power. The combined positive grid of spacing \(\eta/2\) bounds the sum of \(\eta S_n^{-1/2}(1+|\log S_n|)\) through \(\delta\) by \(2\cdot6\) via decreasing right sums. The residual density derivatives are bounded by \(10^{104}s^{-1/2}(1+|\log s|)\). Damping adds at most the sup norm times \(|y|/\Re y\le2\) to their variation. Each offset rule then costs below \(10^{109}\eta\), including endpoints. Together these estimates fit \(10^{400}\epsilon L\).

**S 49–68.** The Lipschitz calculation in E (5) still applies on the longer strip because \(W_y\le N+50,\ N+31\le10^{261}L\), and \(10^{4001}\sqrt\epsilon\,L^{14}<10^{-1000}\). The last inequality follows by differentiating \((1-L)/2+14\log L\) and bounding at the smallest permitted \(L\). Thus the input tolerance \(\sqrt\epsilon/100\) and trial radius \(\sqrt\epsilon\) still give the cost \(.01/W_y\). The propagated bound
\[
 (10^{410}\epsilon L+10^{14}(N+1)\epsilon)(1+(N+1)/36)^{12}
 <10^{3600}\epsilon L^{13}
\]
is within that tolerance. Identity on the original half-plane and then analytic continuation identify the computed branches. With \(D_0=10^{3610}\epsilon L^{13}\), part 6 gives the claimed weaker exponent and the \(O(\epsilon^2 L^{13})\) radius error. This route has a mesh-dependent continuation length and does not by itself separate the squared logarithm.

## III. Displacement on the enlarged parameter interval

For the parameter range in [Strips102.md](Strips102.md), use its bounded-height frame transport (2) and its identification of the continued solutions. Here is a stronger form of the displacement bound with those constants. For \(0<\epsilon\le10^{-840}\) on the local branch and \(L=\log(e/\epsilon)\),
\[
                     |\omega_\epsilon-\omega|\le10^{730}\epsilon L.
\]
In particular the squared-log conclusion of Theorem 89 persists there. No control of the new large-height contours is needed for this rate itself.

Take \(\delta=\delta_0=10^{-20},\ B=10^{90},\ b_{\rm wt}=B/2\). The proof of E (1) works with sum norm \(10^{-42}\). The initial part costs at most \(100/\sqrt{b_{\rm wt}}<2\cdot10^{-43}\) by Part I and the decreasing right sums. The inverse matrix bound on \(s\ge\delta/2\) is \(10^{29}\) by E 35 using the new \(\delta/2\), since the adjugate is bounded by \(10^6\), the critical determinant has modulus at least \(.45\delta\), and \(10^{10}\epsilon\) gives a negligible perturbation. The nonlinear Lipschitz factor is at most \(10^{29}\cdot10^9\cdot10^{-42}=10^{-4}\). Thus the smaller ball is invariant and the same solutions are selected by uniqueness. In particular the coordinate total variations at \(B\) are bounded by \(10^{-42}\).

Use the same measure norm with Lipschitz bound \(\delta^{-2}=10^{40}\). Part I gives normalized sample error \(10^{81}\epsilon L\) and derivative bound \(10^{21}(1+|\log s|)\) for the normalized tilted function. The rule substitution cost of part 5 is therefore below \(10^{85}\epsilon L\), using \(l^{2q_i}<3\) and combined bare mass below one. The full multiplier derivative is bounded by \(10^{93}(1+|\log s|)\) using \(B=10^{90}\). Integrating the primitives costs at most \(21\cdot6\cdot10^{93}\eta\). Hence the initial discrepancy is below \(10^{100}\epsilon L\).

On the complementary part the matrix inverse derivative now costs \(10^{66}\) and the multiplier costs at most
\[
 2(10^{29}+\delta^2(10^{66}+2\cdot10^{29}/\delta))<10^{30}.
\]
Its sup difference costs below \(10^{70}\epsilon\) by the resolvent bound \(10^{58}\cdot10^{10}\epsilon\). The nonlinear star difference at fixed rate costs at most \(10^{10}10^{-42}D_*\) and the direct parameter forcing costs \(10^{12}\epsilon\) in total variation as before. Thus
\[
 D_*\le10^{100}\epsilon L+10^{71}\epsilon+.01D_*,
 \qquad D_*<10^{101}\epsilon L .
\]
Through height 30 the character tests are still admissible. Applying the frame bound (2) of Strips102 with total loss at most \(10^{459}\), the compact seed discrepancy is bounded by
\[
 3(10^{10}10^{101}\epsilon L+10^{14}(B+1)\epsilon)10^{459}
 <10^{572}\epsilon L.
\]
This bound is below \(10^{-250}\) throughout the range. The regular charts and stationary minimum comparison of part 6 cost \(10^{151}\), and scaling back costs at most \(d\) and the additive \(2\epsilon|\omega|\). This proves the announced \(10^{730}\epsilon L\) bound, including the return to the original variable.

## IV. Cross-check of the chart inversion

After the widening to \(h\le10^{-20}\), this section checks [Inversion102.md](Inversion102.md) assuming the estimates for the analytic chart there. Its mesh \(h=-\log(1-\epsilon)\) differs from the half-index of Part I. The comparison lines at \(2,3/2\) avoid evaluating any difference at the two distinct folds.

**Compact input and collar.** I replayed [compact102.py](../computations/compact102.py) with the additional checks of the function checked in [axis101.py](../computations/axis101.py), imported after installing the perturbed residual builder and before calling cart. This gives 1,783 successful checks, accounting for 1,739 nonseed tiles and two independent 22-step delayed evaluations. The checks include \(M<34\), \(K<.38\) for the original proposal derivatives, and sufficient series precision. The additive allowance \(10^{-16}\) belongs inside multiplication by the row sum of the preconditioner. At parameter differences at most \(2h\), Cauchy on the two .009 current-input disks bounds the change of the preconditioned derivative by \(2\cdot34\cdot 2\cdot10^{-17}/.009<10^{-12}\). For self-mapping one may estimate the parameter mismatch uniformly at the actual displaced current and delayed arguments, then pay the original nonlinear bound. This explains why the delayed linear gain need not change.

The collar Cauchy derivative includes the new delayed error before differentiation. The nominal central data change by less than \(10(4.4\cdot10^{-13})+10^{-16}\), with zero central truncation contribution. Multiplying by the bound 1000 from [Contour100.md](Contour100.md) §3 stays within its \(10^{-7}\) radius-five allowance. The direct occurrence of \(\alpha,\chi\) in the eliminated equation and observable is covered by the new intervals. The anchor at \(117/64\) remains in the smaller-root region. The regular-edge integral checks use the nominal Jacobian formula, so one must also pay its parameter error. Even the coarse \(2\cdot10^{-14}\) costs at most \(9(5/16)e^{15/16}2\cdot10^{-14}<2\cdot10^{-13}\), inside the .001 slack of either lower bound. The subtracted constant is real.

**Terminal frequencies.** On the compact vertical parts, the common proposal errors give \(2\cdot200\cdot7\cdot10^{-12}=2.8\cdot10^{-9}\) at \(x=2\) and \(2\cdot200\cdot5.1\cdot10^{-11}=2.04\cdot10^{-8}\) at \(3/2\), with room for the two direct parameter terms. For the vertical tails, the disk radius \(.08v\) gives a factor \(2/(.08v)^2\) for each character after two integrations by parts. The lower endpoint has the two terms from the value and first derivative at 60, on a disk of radius 4.8. The full-band endpoints cancel because the shift by \(2iH\) exchanges characters and \(e^{2iHS}=(-1)^n\). Equivalently the corresponding positive half-band endpoint has vanishing real part in the combined integral. At the artificial breakpoint \(L\) only a nonnegative majorant integral is split. Evaluating the bound in §2 at \(S=.001\) gives less than \(3.4\cdot10^{-7}\), using
\[
 D(60)<1.56\cdot10^{-14},\qquad
 \int_L^\infty v^{-5/2}dv=2L^{-3/2}/3 .
\]
All terms decrease with \(S\).

**Signs.** The real half-ray contributes half the full folded integral. This gives the factor \(2\pi\) for the continuous density and \(2\pi/h\) for the discrete coefficient. The three lower estimates on \(x=2\), using the successive gamma bounds and endpoint exponentials in §3, exceed \(8.2\cdot10^{-5},2.09\cdot10^{-6},2.02\cdot10^{-6}\), respectively. Adding \(2(26\cdot3\cdot10^{-9}+34\cdot5\cdot10^{-14})\) to the tail error still costs less than \(6\cdot10^{-7}\).

On the slit line, integration by parts gives \(B(c)/S+\Im F_+'(c+i0)/S^2\) from the endpoint at zero. The minus character is real there. The potentially negative coefficients in the two vertical lower bounds at \(S=3\) are \(-.278\) and \(-.569\). As \(S\) increases, the numerators increase and the denominator is at least 9, so the lower bounds \(-.278/9,-.569/9\) remain valid. Adding the retained cut contributes at least \(.375/9,1.617/9\) respectively. The resulting margins are \(.097/9,1.048/9\), each safely above the \(2\cdot10^{-6}\) comparison cost. This use of the **unscaled** vertical comparison error is uniform in the order.
