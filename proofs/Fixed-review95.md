# Theorem 52. Fixed order, moving poles and allocation

Review. Line numbers count blank lines in [Feedback94.tex](../paper/Feedback94.tex) of edition 94. The numerical and analytic checks below use the normalization of [Powers94.tex](../paper/Powers94.tex). The main statement survives. The proof needs fixed order and fixed strictly subcritical rate. I found an additional classification of all pairwise allocation switches and a reason why none of these switches can lose a Taylor mode. The last two sections before the test code give the argument.

## Statement and dependence on Theorem 51

* **3–8.** Read “nonzero Taylor indices” as indices of nonzero coefficients. Keep a monic *real* recurrence as in §240. It can be lower order before the lower bound forces exact degree. Fixed factors refer to physical roots, each of multiplicity at least one. The active exponents can have gaps. The one-pole stationary mass \(A=\lambda^{-2}-q_\lambda\) differs from the trajectory amplitude in §106. Both are positive. The normalized sequence \(Y_i\) below is a polygon divided by \(p_{B+i}\), rather than a physical tap.
* **10–18.** The constant is strictly positive. The omitted index \(k=n_d\) has \(\gamma_k\ne0\), \(|h|<|h_j|<1\), and \(|\xi|<1\). Leading optimality means convergence to the displayed constant on the indicated scale. No exact minimizer assumption is needed. The allocation rule compares constants, so at a tie it makes no claim about the sign of a smaller finite-budget difference.
* **20.** Existence of \(n_d\) at *every* subcritical rate follows from infinite support in Theorem 51. For a particular degree only the corresponding finite jet and its nonzero terms are needed. With \(\gamma_1,\ldots,\gamma_d\) all nonzero the power is \(2d\). Theorem 51 gives this at \(\lambda_0\), away from a countable union of finite exceptional sets simultaneously for all \(d\), and in an order-dependent neighborhood of \(\lambda_0\). Neither uniformity as \(d\to\infty\) nor a common open neighborhood for every degree follows from this reasoning. At a fixed rate §197 gives \(|\delta|\sim c_\lambda \mu^B\) for \(c_\lambda>0\). Replacing \(B\) by \(N-d\), the ratio of excesses for successive fixed orders is asymptotic to a positive constant times \(\mu^{2N(n_{d+1}-n_d)}\). The factor \(r^{-1}\) from the changed seam is part of this constant. This verifies the claimed big O comparison even if a mode disappears.

## Can an unbounded or degenerate recurrence beat the price?

* **25.** For the physical polygon \(P_j=\sum_{\ell\ge1}\ell\beta_{j+\ell}\), the absolute second moment gives
\[
 \sum_{j\ge0}|P_j|\le\sum_{m\ge1}\tfrac12 m(m+1)|\beta_m|.
\]
It justifies both the recurrence and absolute cancellation of the weighted tangent terms, since \(p_j\widetilde X_j=p_j/\lambda^2-P_j\). This avoids assuming that a completely arbitrary competitor has normalized heights bounded at infinity. A forward tap equation starting at \(B+1\) suffices for the polygon equation at \(B\). Second differences recover the taps for \(j\ge B+1\). Pad any lower degree by powers of the shift, which preserves every required factor and each forward equation. If the padded physical polynomial is \(Q\), the normalized one is \(P(x)=r^{-d}Q(rx)\).
* **27–32.** By §241, \(v/\delta\to1\), \(v\ne0\) by §147, and the analytic tail is bounded by \(C|v|^{k+1}|z|^{(k+1)i}\). The omitted \(k\)-term has a *negative* coefficient in the true polygon. Its sign in the trial-minus-true error is positive. The construction of §248 with all perturbation coefficients zero is an independent admissible upper trial before solving the extremal problem. For bounded scaled excess the nonnegative tangent remainders in §76 apply at the fixed rate by the two simple stationary switches. On each fixed seam window, the weight divided by \(p_B\) stays bounded away from zero. The truncated curvature bound first forces entry into the local neighborhood, then an \(O(|v|^k)\) site bound. This argument does not assume positivity of the competing taps.
* **34–43.** The equations use only sites \(0,\ldots,2d-1\). The coefficient norm multiplier on the error is essential. Inverting the fixed Vandermonde and interpolating \(P-x^d\) gives \(\|P\|_1 \le C_0+C_1|v|^{k-n_{d-1}}\|P\|_1\). Absorption works because \(k>n_{d-1}\). The limiting polynomial has \(d\) distinct nonzero real roots. Taking disjoint small real intervals avoiding zero with opposite signs at the endpoints catches one root per interval and exhausts the degree, counting multiplicities. This rules out collapsed complex pairs, repeated poles, zero padding, and lower-degree representations along every bounded-price sequence. In particular, an unused mode cannot absorb a pinned factor.
* **43–47.** At \(\alpha_j\) the other \(d-1\) factors are uniformly separated from zero for large \(B\). Division gives the stated displacement. For \(j\notin J\) the root in the interval is the exact prescribed one, since the polynomial contains its factor. There is no need to label free roots before localization.

## Limit problem and construction

* **51–60.** The finite Vandermonde at \(t_j\) is invertible with bounded inverse. The power difference on the first \(d\) sites has order \(|v|^{k-n_j}\), hence after multiplication by \(C_j\) order \(|v|^k\). Products of amplitude errors with pole changes and second-order changes of powers times \(C_j\) are both \(O(|v|^{2k-n_j})\) on fixed windows. This is little o of \(|v|^k\), also when \(k-n_j=1\). The derivative of the power supplies exactly \(i/\alpha_j\), including the sign of negative nodes. Scaling by \(v^k\) retains the parity of the phase.
* **62–63.** On a diagonal subsequence retain finitely many nonnegative cell remainders and then enlarge the windows. The limiting cell Hessian is positive definite. Its weighted form controls the sum of squared \(g_i\)'s and justifies regrouping on the whole line. Simultaneously reversing both errors does not change a cell quadratic form. After dropping the left squares the remainder divided by \(U\) is
\[
 (1-\xi^2)g_0^2+\sum_{i\ge0}(g_{i+1}+\xi g_i)^2
 =\sum_{i\ge0}(g_i+\xi g_{i+1})^2.
\]
Both expansions have coefficient one at \(g_0^2\). Omitting the seam term would give a different problem. Here \(S^*\) denotes removal of the first coefficient as explicitly defined in §239, independent of §240's sequence-shift naming.
* **65–69.** The varying directions pair with a function by evaluation and \(h_j\) times derivative at \(h_j\). For a double node both constraints are present and \(h_j\ne0\). Their common annihilator is precisely \(\Theta H^2\) by division by the finitely many Blaschke factors. Taking orthogonal complements verifies the model space directly. On each pair of directions \(T\) is triangular with diagonal \(1+\xi h_j\ne0\), so its image is the full varying space. The projection of \(k_h\) onto \(\Theta H^2\) is \(\Theta(h)\Theta k_h\) since the nodes are real. This yields the claimed *square* of the product and uniqueness, with no unaccounted constant. At \(d=1\), \(h=-\xi\), giving \(\Omega\pi_1^2\) or \(\Omega\pi_1^4\), in agreement with §§106–109.
* **73–83.** Each \(C_j\) is nonzero eventually. Choose \(1<M<1/s\). Then \(r M<1\), and \(|t_j^i-\alpha_j^i|\le i M^{i-1}|t_j-\alpha_j|\) for \(i\ge1\). This proves the right envelope, including the amplitude corrections. Finite displacement outside the local box is allowed. The tangent remainder has at most linear growth in displacement by the global Lipschitz bound. Outside a fixed radius this is bounded by a constant times its square. The resulting summable bound has ratio \(rM^2<1\) apart from a polynomial.
* **85–86.** In normalized units multiply the seam correction by \((rz)^\ell\) on the left. In weighted units \(s^{-\ell}(rz)^\ell=(-\xi)^\ell\) as required. For the cell from \(B-\ell\) to \(B-\ell+1\), the bound on scaled cost is \(Cr^{-\ell}|rz|^{2(\ell-1)}=(C/r)(rz^2)^{\ell-1}\). It is still valid at the origin with the left change set to zero and the right-only second derivative from §212. The omitted reflection tail tends to zero. Strict interior for the finitely many early positive sites and convergence to a strictly interior stationary point give the common margin.
* **88–93.** Second differences start at power \(i-1\). Dividing the taps by \(p_B(rt_0)^{i-1}>0\) leaves \(A(1-r)^2+o(1)\) uniformly in \(i\), because \(|t_j/t_0|<1\) and the other amplitudes sum to \(O(|v|)\) at fixed order. The seam tap also uses the right neighbor, which remains interior. Earlier taps use §70. The decaying polygon and fixed origin recover the first moment by telescoping, and the origin tap fixes the total mass. Absolute second moments are finite by geometric decay. This single upper competitor incurs zero penalty at every \(D\ge0\). Together with the penalty-independent lower bound, this proves uniformity even for a sequence of diverging widths.

## Motion, signs and independent arithmetic checks

* **97–104.** Bounded normalized coefficients have convergent subsequences. At leading optimality the quadratic bound forces every right limit to be the same minimizer. Independence of the partial fractions then gives convergence of the parameters themselves. For \(a=h_j\), \(\sum i a^i x^i=(1-ax)^{-2}-(1-ax)^{-1}\). Thus the coefficient of the double pole of \(Tg\) is exactly \((1+\xi a)b_j^*\). Rational continuation in §249 is legitimate after the equality of power series is known. The evaluation denominator \(1-h/a\) is positive because \(|h|<|a|\). Other nodes have distinct reciprocals. The computed displacement is nonzero. In mixed cases one can sharpen the sign rule to
\[
 \operatorname{sgn}(b_j^*)=\operatorname{sgn}(\gamma_k)(-1)^{\,\#\{\ell>j:\ \ell<d,\ \ell\notin J,\ n_\ell\equiv n_j\pmod 2\}} .
\]
Indeed the sign contributed by each pinned node is that of \((h-h_\ell)(h_j-h_\ell)\). It is negative exactly when \(h_\ell\) is strictly between \(h\) and \(h_j\). For the physical pole motion one still multiplies by \(r\alpha_j v^k/C_j\).
* **104–108.** The identity follows by subtraction of squares. Strict positivity of the gain factor uses distinctness in addition to the interior-node assumption. The best allocation at a fixed number of freedoms minimizes a product of positive independent factors.
* **110–121.** I reran modes94.py with ordinary Python assertions enabled, site initialization disabled and no bytecode writes. Its interval outputs agree with all ten rounded prices. The two single-move values are in \((0.446417861917,0.446417861918)\) and \((0.483708846912,0.483708846913)\). The program's order-\(n\) coefficient rescales as \(x_n/A^{n-1}\), because its normalized germ has derivative one. The exact test at the end of this note separately solves the original reflected Gram problem for 372 rational instances, including all mixed masks through degree five on both dense and gapped exponent lists. It verifies 774 free shifts, every amplitude, and the minimized cost. These rational tests stress the projection formulas independently of whether each synthetic parameter pair lies on the physical rate curve. They do not certify the analytic limit.

## Every pair of allocation priorities crosses at most once

Here \(j<\ell<k\) denote **exponents**, including possibly \(j=0\), and \(k\) denotes the omitted exponent. Define \(\tau=\lambda/2\), \(s=e^{-\tau}\), \(u=\mu\), \(a_m=s(-u)^m\). Consider priorities of the formal nodes \(a_j,a_\ell\) at target \(a_k\). Whenever these modes occur in Theorem 52 these are its actual priorities. A smaller factor is preferred. Rank the factors by
\[
 \Delta_m=|\operatorname{atanh}a_m-\operatorname{atanh}a_k|
\]
because \(|b_{a_m}(a_k)|=\tanh\Delta_m\).

**Monotonicity of \(u\).** Direct common-denominator simplification of §74 gives
\[
 \kappa=\frac{2\sinh(2\tau)+8\sinh\tau-2\tau\cosh\tau}{2\sinh\tau+\tau}
       =2\cosh\tau+4g,\qquad
 g=\frac{2\sinh\tau-\tau\cosh\tau}{2\sinh\tau+\tau}.
\]
Here \(g>0\) below onset. The numerator of \(g'\), over \((2\sinh\tau+\tau)^2\), is
\[
 -2(1+\cosh\tau)(\sinh\tau-\tau)-\tau^2\sinh\tau<0.
\]
Consequently \(\kappa-\kappa'=2s+4(g-g')>2s>2su\). Differentiating \(s\kappa=u^{-1}+s^2u\) yields \((u^{-2}-s^2)u'=s(\kappa-\kappa'-2su)>0\). The limits of \(u\) are \(1/3\) and \(1\) by §§74 and 103.

**Classification.** The earlier node \(j\) is strictly farther unless it has the target sign and \(\ell\) has the opposite sign. This follows by comparing the absolute inverse hyperbolic tangents. In the exceptional parity case put \(p=k-j\) and \(q=\ell-j\), so \(p\) is even and \(q<p\) is odd. Subtracting \(2\operatorname{atanh}|a_k|\) from \(\operatorname{atanh}|a_j|-\operatorname{atanh}|a_\ell|\) and comparing the hyperbolic tangents shows that \(\Delta_j-\Delta_\ell\) has the sign of
\[
 G=(1-u^q)(1+s^2u^{2k})-2u^p(1-s^2u^{j+\ell}).
\]
Rearrange this as
\[
 (1-u^q)(1-u^p)^2-
 (1-s^2u^{2j})\bigl[2u^{p+q}+(1-u^q)u^{2p}\bigr].
\]
Thus \(G>0\) precisely when
\[
 \frac{u^{-p}-1}{1-u}\frac{1-u^p}{2u^q/(1-u^q)+u^p}
 >
 \frac{1-s^2u^{2j}}{1-u}.
\]
The first factor on the left is \(\sum_{m=1}^{p}u^{-m}\). Both factors decrease strictly. The right side equals \(\sum_{m=0}^{2j-1}u^m+(1-s^2)u^{2j}/(1-u)\) and increases strictly, including when the sum is empty. In particular the difference has strictly negative derivative in \(\tau\). The limiting sign of \(G\) is positive at zero rate by \(1-u-2u^2>0\) there, and negative at onset since \(s<1\). Every such pair therefore has one simple crossing in the full open band.

**Location relative to the stride threshold.** At \(\lambda_0\), \(1/2<u<3/5\) and \(s^2=(2u-1)/u^2\) by §243 and the threshold bracket in §198. For \(p\ge4\), \(G\ge1-u-2u^4>0\). For \(p=2\) necessarily \(q=1\), and
\[
 G=(2u-1)(1+u)\bigl[(2-u)u^{2k-3}-1\bigr]<0
\]
since \(k\ge2\) and \((2-u)u<1\). Thus the last two exponents exchange priority before the stride threshold and every other crossing occurs after it. At the threshold Theorem 51 gives the unbroken list. In degree \(d\ge2\) the unique order in which to free poles is
\[
 d-2,\quad d-1,\quad d-3,\quad d-4,\ \ldots,\ 0,
\]
with the decreasing suffix omitted at \(d=2\). For each fixed \(d\) and number of freedoms, strict comparisons of finitely many leading constants imply the same unique winning allocation for all sufficiently large budgets uniformly over noise widths.

For fixed gaps \(p,q\), shifting the three exponents together up by one strictly increases the right side of the comparison at fixed rate and moves the crossing strictly earlier. The crossings decrease to the unique rate with \(2u_*^p+u_*^q=1\). Indeed for fixed rate the terms involving \(u^{2j}\) tend to zero, giving limiting sign \(1-u^q-2u^p\). Testing on either side of the putative limit proves the assertion. The limit for \(p=2,q=1\) is the rate with \(u_*=1/2\).

## No missing mode at any allocation crossing

The crossing calculation used formal nodes. At an actual pairwise crossing defined above **every coefficient of positive index is nonzero**. This makes all these crossings genuine in Theorem 52 with \(d=k\). For arbitrary rates away from the crossings, the priorities still apply to the subsequence of present indices. This proof extends §§243–244.

**Field and specialization.** The equation \(G=0\) gives
\[
 s^2=R(u)=
 \frac{2u^p-(1-u^q)}
      {u^{2j}\bigl(2u^{p+q}+(1-u^q)u^{2p}\bigr)} .
\]
The positive root \(u_*\) of \(2u_*^p+u_*^q=1\) is simple and the denominator is positive there. Thus \(R\) is no square over \(\mathbb Q(u)\). From the expression for \(\kappa\) and \(s\kappa=u^{-1}+s^2u\),
\[
 \tau s=\frac{(1-s^2)(1+4s+s^2-u^{-1}-s^2u)}
                  {1+s^2+u^{-1}+s^2u}.
\]
If the actual \(u\) were algebraic then \(s\) and \(\tau>0\) would be algebraic, contradicting Hermite–Lindemann since \(s=e^{-\tau}\). Evaluation embeds \(\mathbb Q(u,\sqrt{R(u)})\) in the reals at the actual crossing. In the normalization \(x(t)=\phi(-At)/A\), its coefficients and both switches are in this field by the coefficient recursion of §§241 and 243. The exponential relation between \(s\) and \(\tau\) is used only at the actual point.

Take \(u\downarrow u_*\) on the positive square-root branch of the symbolic formulas. Put \(w=1/u_*>1\) and \(c=-2\lim\tau s=2(w-1)/(w+1)>0\). With switch displacements \(sW_\pm\), divide the upper switch and row equations by \(s\), retaining the lower switch unchanged. Their limiting equations are
\[
 W_-=\log(1-x)/c,\quad
 e^{cW_+}=(1-2W_+)(1-x),\quad
 2W_+(t)=W_-(t)+W_-(-t/w).
\]
In the lower and upper switch equations before solving, the linear divisors are \(c/2\) and \(1+c/2\). Set \(a=\log(1-x)\) and \(b=(a(-t/w)-a(t))/2\). Elimination gives
\[
 e^b=1-\frac{a(t)+a(-t/w)}c,\qquad a'(0)=1.
\]
Writing \(\epsilon_n=(-1)^n\), the new degree-\(n\) divisor for \(a\) is \((w^{n-1}+\epsilon_n)/((w-1)w^{n-1})\), nonzero for \(n\ge2\). The linear relation in degree one holds as a field identity by injective evaluation. These facts justify the coefficientwise limit by induction, including regularity of the scaled switches.

**Binary reduction for an algebraic \(w\).** Put \(A_n=(4w)^{n-1}a^{(n)}(0)\) and \(X_n=(4w)^{n-1}(e^a)^{(n)}(0)\) for \(n\ge1\). Both first terms are one. For \(m=n-1\ge1\), differentiation gives
\[
 \begin{aligned}
 (\epsilon_n+w^{n-1})A_n
    &=(w+1)\sum_{i=0}^{m-1}\binom mi
      (\epsilon_{i+1}-w^{i+1})A_{i+1}
      (\epsilon_{m-i}+w^{m-i})A_{m-i},\\
 X_n&=A_n+4w\sum_{i=0}^{m-1}\binom mi A_{i+1}X_{m-i}.
 \end{aligned}
\]
To see the first formula, multiply derivatives of \(b,e^b\) by \(2w^n\) before the \(4w\) scaling. Their multipliers on \(a^{(n)}(0)\) are \(\epsilon_n-w^n\) and \(-(w+1)(\epsilon_n+w^n)/(w-1)\). The second minus the first is \(-2w(\epsilon_n+w^{n-1})/(w-1)\). Each internal product of derivatives in \((e^b)'=b'e^b\) carries a factor \(1/2\) under this initial scaling. Isolation of the new term gives the stated recurrence.

The number \(w\) is a root of the monic integer polynomial \(W^p-W^{p-q}-2\). Every root has modulus at least one by the triangle inequality, and \(w\) itself has modulus strictly greater than one. Hence the absolute constant term of its monic minimal polynomial is greater than one and divides two. It equals two. In particular \(w\mapsto0\) defines a reduction \(\mathbb Z[w]\to\mathbb F_2\). Work in the localization at its kernel. Every divisor \(\epsilon_n+w^{n-1}\) for \(n\ge2\) maps to one. Each factor in the first sum reduces to one by induction, apart from the binomial coefficients whose sum is \(2^m-1\). The second recurrence gives the same residue. Thus \(A_n\equiv X_n\equiv1\) in the residue field. Every positive coefficient of \(x=1-e^a\) is nonzero in the symbolic limit and hence at the actual crossing by injectivity. The rescaling preserves nonvanishing.

This argument concerns equality of two leading pole-allocation gains. It does not determine which of two allocations with equal leading gains wins at a particular finite lag.

## Independent rational Gram check

The test evaluates the reflected quadratic form using the sequence basis \(a^i,i a^i\), including the seam mass. It solves the exact normal equations by elimination. For an extra check of the amplitudes, write \(R_j(x)=(1-h_j x)^{m_j}\gamma_k(1+\xi h)\Theta(h)\Theta(x)/(1-hx)\). At a free pole the coefficient of \((1-h_jx)^{-1}\) is \(-R'_j(1/h_j)/h_j=(1+\xi h_j)a_j-b_j^*\). At a fixed pole it is \(R_j(1/h_j)=(1+\xi h_j)a_j\).

```python
from fractions import Fraction as F
from math import prod

count = shifts = 0
for s, z in [(F(2,3),-F(1,2)), (F(8,9),-F(9,10)), (F(1,9),-F(18,19))]:
    xi = -s*z
    def inner(p,q):
        a,u = p
        b,w = q
        x = a*b
        A,B = (a,a+xi) if u else (a+xi,0)
        C,D = (b,b+xi) if w else (b+xi,0)
        return ((1-xi**2)*(1-u)*(1-w) + A*C/(1-x)
                + (A*D+B*C)*x/(1-x)**2 + B*D*x*(1+x)/(1-x)**3)
    for seq in [(0,1,2,3,4,5),(0,1,4,6,7,12)]:
        nodes = [s*z**i for i in seq]
        for d in range(1,len(nodes)):
            h = nodes[d]
            t = (h,0)
            gamma = F(1) if d == 1 else F((-1)**d*17,9)
            for mask in range(1<<d):
                H = nodes[:d]
                m = [1+((mask>>j)&1) for j in range(d)]
                J = [j for j in range(d) if m[j]==2]
                W = [(a,u) for j,a in enumerate(H) for u in range(m[j])]
                b = [-gamma*inner(i,t) for i in W]
                G = [[inner(i,j) for j in W]+[v] for i,v in zip(W,b)]
                for j,row in enumerate(G):
                    assert row[j] > 0
                    row[:] = [v/row[j] for v in row]
                    for i,c in enumerate(G):
                        if i != j:
                            c[:] = [u-c[j]*v for u,v in zip(c,row)]
                sol = [row[-1] for row in G]
                cost = gamma**2*inner(t,t)-sum(x*y for x,y in zip(sol,b))
                def bl(a,x):
                    return (x-a)/(1-a*x)
                scale = gamma*(1+xi*h)*prod(bl(a,h)**k for a,k in zip(H,m))
                assert cost == scale**2/(1-h*h) and cost > 0
                for j in range(d):
                    a = H[j]
                    w = 1/a
                    R = scale*(w-a)**m[j]/(1-h*w)
                    R *= prod(bl(u,w)**p for u,p in zip(H,m) if u!=a)
                    if j in J:
                        displacement = R/(1+xi*a)
                        assert sol[W.index((a,1))] == displacement != 0
                        flips = sum(1 for l in range(j+1,d) if m[l]==1 and H[l]*a > 0)
                        assert displacement*gamma*(-1)**flips > 0
                        if len(J)==d:
                            assert displacement*gamma > 0
                        shifts += 1
                        logder = (2/(w-a)+h/(1-h*w)
                                  +sum(p*(1/(w-u)+u/(1-u*w))
                                       for u,p in zip(H,m) if u!=a))
                        amp = (-R*logder/a+displacement)/(1+xi*a)
                    else:
                        amp = R/(1+xi*a)
                    assert sol[W.index((a,0))] == amp
                count += 1
print(count, "exact Gram problems,", shifts, "free pole shifts")
```
