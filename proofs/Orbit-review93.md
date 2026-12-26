# Theorem 47 and the logarithmic variation of the true orbit

Audit of [Crossing92.tex](../paper/Crossing92.tex), lines 1–217, counting blank lines. Prior inputs are [the scalar optimum](../paper/SharpSingle85.tex), [the uniform equivalent](../paper/Fixed87.tex), [the boundary map](../paper/Actual88.tex), [the ranking](../paper/Phase90.tex), [bounded-prefix exclusion](../paper/Sharp90.tex), and [the cubic expansion](../paper/Tie91.tex). The argument concerns a small fixed positive-rate band about \(\lambda_0\), integer observations, the scalar exponential target, and prescribed or free continuation separately. I found no error invalidating Theorem 47. The restrictions to sufficiently large budgets and a neighborhood matter.

## Reading the proof

* **Lines 1–31.** The sign convention is \(P_2-P_1>0\) for stride one. The signed error \(e=y_N(h_0)\) is positive at odd \(N\), negative at even \(N\). Both limiting shifts are negative and the prescribed one is smaller. Since \(N|e|\to0\), the first displacement determines the left-to-right ordering. The positive \(Ne^2\) term eventually dominates the bounded \(O(e^2)\) remainder. Subtracting the two displacements and using the reverse triangle inequality gives the stated length. “Precisely” refers to winning strides. There is no assertion that all parameters of the minimizing filter are unique.
* **Lines 35–39.** Both arguments of a cell enter the original kernel linearly, with right factor \(r\). In physical order the knot at \(j\) contributes with factors \(p_{j-1}/p_j=1/r\) and \(1\) after division by its local positive weight. The equation therefore has the stated normalization. For \(j\ge1\) the base endpoints are positive and the kernel is strictly convex in the local coordinate with second derivative \(e^{-\lambda t}>0\). A mixed cell has two distinct interior simple zeros. At the origin, the fixed zero and the sign change before the right endpoint imply a strictly negative derivative at the fixed zero and a strictly positive derivative at the other zero. When differentiating the first cell freeze the left endpoint. Uniform separation of the other switches follows from the regular limiting stationary pair and the finite prefix, after shrinking the parameter interval. On one common neighborhood the derivatives of each finite triple map of every required order are uniformly bounded. Taylor expansion with the next derivative bounded proves differentiability in the supremum norm. For the image in \(c_0\), the limiting stationary triple gives zero for every rate. Pure rate derivatives of this centered limiting equation also vanish. Mixed derivatives applied to \(c_0\) directions tend to zero because at least one direction tends to zero.
* **Lines 41–47.** The row limit is \((a,b,ra)\) in physical order. At \(\lambda_0\) it satisfies \(b=2a>(1+r)a\). On a sufficiently late tail the sum of the absolute off-diagonal entries divided by the diagonal is uniformly below one and the diagonal stays bounded away from zero. Only the earlier rows are replaced by identity rows. The norm of the resulting diagonally scaled perturbation is strictly below one even at the first unchanged row. For the original operator the \(r^j\) sum is absolutely convergent for bounded \(v\). Reindexing combines the two incidences of each cell with the same weight, with \(v_0=0\). Each mixed interior cell has positive definite two-switch Gram form, and the initial cell has positive curvature in its right coordinate. Thus a nonzero vector has strictly positive total form. This proves injectivity, without requiring that the weighted norm be equivalent to the supremum norm. If \(I+T\) with \(T\) of finite rank is injective, its restriction to \({\rm range}(T)\) is bijective there. For a right side \(h\), solve \((I+T)u=-Th\) on that range and take \(h+u\). The inverse is bounded. This argument applies after composing with the inverse of the modified operator. The ordinary Banach implicit function theorem now applies. The actual centered sequence is continuous in \(c_0\) by finite-site continuity and the uniform tail bound from §§73–75, so it follows the local branch.
* **Lines 49–50.** For the second application the boundary varies around a positive stationary height, with no fixed zero. Here all the rows are stationary and strict diagonal dominance applies directly. The spatial derivative at boundary increment zero solves the linear recurrence with value one at the boundary. Substitution gives \(z^j\), where \(z=-\mu\), because \(a+bz+ra z^2=0\). Invertibility on \(c_0\) excludes a growing component. Each actual late suffix is small in the entire supremum norm uniformly in rate, so it belongs to that branch. Only its local uniqueness is needed.
* **Lines 54–68.** Smooth division by \(x\) follows from \(f(\lambda,x)=\int_0^1 F_x(\lambda,sx)\,ds\). Near zero \(f\) is negative and has modulus strictly between zero and one. Dividing the product rule for \(y_{j+1}=y_jf(\lambda,y_j)\) by \(y_{j+1}\) gives both terms in the displayed equation. By §75, the first late denominator is separated from zero on the chosen band. Iteration of \(|R_{j+1}|\le(1+C|y_j|)|R_j|+C\) and \(\prod(1+C|y_j|)\le\exp(C\sum|y_j|)\) give \(R_j=O(j+1)\). Subtracting \(z'/z=\mu'/\mu\) leaves \(O((j+1)\mu^j)\) since \(f_\lambda/f\) differs from its stationary value by \(O(|y_j|)\). This proves the stated estimates for full-rate derivatives.
* **Lines 70–82.** For the product over \(i\) sites, \(|f_{B+j}-z|\le C|\delta|\mu^j\) and the total derivative discrepancy is at most \(C(B+j+1)|\delta|\mu^j\). In the telescoping sum of \(i\) terms, each derivative hitting an unchanged factor costs a bounded constant, with at most \(i-1\) such choices. The other factors contribute \(\rho^{i-2}\). A derivative hitting the discrepancy itself has at most \(C(B+i)\) loss, and \(i(B+i)\le 2Bi^2\) for \(B,i\ge1\). This gives the uniform estimate. For \(i=K\) take the reciprocal square near \(m=z^K\ne0\), including the derivative of \(t^{-1}\). The bound relies on the restriction \(K=1,2\).
* **Lines 85–91.** With fixed \(v_0\) the difference between the unpenalized prefix value and the sum of its tangent remainders is constant in the free earlier coordinates, by interior stationarity. The reference has squared norm bounded by \((u-1)^2/(1-r\mu^2)\). The improvement radius in unscaled coordinates is \(O(\delta^2)\) by §205. Division by \(|\delta|\) gives \(O(|\delta|)\). The whole sphere at a fixed small unscaled radius costs more than the center, so continuity gives an interior minimizer and convexity excludes every minimizer outside. Strict local curvature gives uniqueness. Invertibility in finite dimensions is enough for smooth dependence for each \(B\). Uniform distance to the faces follows from the stationary interior and finitely many strictly interior sites. Thus both the exact prefix and its joined tail lie in the box through \(N+1\) off the fixed origin. The continuation multiplier \(t(1-\delta d/A)\) is in \((0,1)\) for large \(N\) uniformly on the compact parameter box. By the recurrence of the second differences all further taps are positive. This gives the exact zero-penalty conditional value uniformly for all \(D\), even unbounded \(D\).
* **Lines 93–98.** At fixed seed and drift the endpoint values \(v_0,v_B\) have zero derivative. The free derivatives of the cost vanish at the minimizer. The Hessian integral is exact with weight \(1-s\). At a bounded scaled displacement it only uses derivatives near the true pair. Differentiating the integrand in rate at fixed \(V\) gives the partial derivative of the Hessian and a third derivative applied to \(Y'+s\delta' V\). One further derivative in \(V\) is bounded using uniform fourth derivatives and bounded \(|V|\). Including the weight derivative gives \(CB r^{-l}|V|\) as a bound for the pair gradient. The estimate \(\sum_{l=1}^B r^{-l}|V_l|^2\le(1+r^{-1})\|v\|_r^2\) for pairs \(V_l=(v_l,v_{l-1})\) and weighted Cauchy–Schwarz prove the comparison. At each fixed rate compare only the partials in that rate's metric. There is no requirement of uniform equivalence of these growing-dimensional metrics across rates.
* **Lines 101–109.** Centered pairs differ from stationarity by \(O(|\delta|\mu^{-l})\), with derivative \(O(B|\delta|\mu^{-l})\). On the finite initial segment the same estimates follow by enlarging constants since \(|\delta|\asymp\mu^B\). The rate derivative of the weight costs at most \(B\) in the finite sum. The geometric factor for differences is \((r\mu)^l\), after absorbing a fixed shift of one in the exponent. The cut cell costs \(O(B r^{-B}(r\mu)^{2B-2})\), and the stationary infinite tail is bounded by a multiple of \(\sum_{l\ge B} l(r\mu^2)^l\). Both fit \(O(B|\delta|)\). In the infinite quadratic the omitted derivative of the reflection itself contributes zero because each free coordinate is stationary. The series including that derivative is absolutely summable with an extra factor \(l\). One should take the comparison first at the partial holding the reflected coordinate values fixed, as the text does.
* **Lines 111–119.** Use \(w_{l+nK}=v^n w_l+d\sum_{j<n}v^j\) and \(v=1-\delta d/A\), with \(A=\lambda^{-2}-q_\lambda>0\) in this formula. The derivative is bounded by \(CB|\delta|\) for \(v\), and by \(CB|\delta|(1+n)^2M^n\) for the difference from the polynomial approximation \(w_l+nd\). This argument works also at \(v=1\) and avoids a division by \(v-1\). The differentiated orbit term follows from lines 70–82. The centered true pair and its derivative use \((B+i+1)\mu^i=O(B)\), uniformly in \(i\).
* **Lines 122–133.** For small \(v\) the smooth integral Hessian gives the estimates after subtraction of the stationary quadratic. For remote \(v\), there can be a repeated zero or a zero at a cell end. For every fixed pair the exceptional zero set has measure zero by strict convexity. Along convergent parameter sequences the sign converges at every point outside that limiting zero set. The local majorant from the smooth kernel justifies differentiation of the absolute integral and continuity of all its first derivatives. Endpoint derivatives are bounded and the direct rate derivative is \(O(1+|v|)\), with centering motion included. Differentiating the tangent with respect to the base needs a Hessian only at the regular base. For \(|v|\ge c_0>0\) the resulting linear growth of \(U_X\) fits \(C|v|^2\), and the quadratic growth of \(U_\lambda\) fits \(C|v|^3\). A global bound on the Hessian at trial cells would not follow here.
* **Lines 135–148.** The bounds give \(|X|=O(|\delta|)\), \(|X'|=O(B|\delta|)\), \(|v|=O(|\delta|A_i)\), \(|v'|=O(B|\delta|A_i)\). Each term of \(\frac{d}{d\lambda}(U/\delta^2)\), including the denominator derivative, is \(O(B|\delta|A_i^3)\). For the quadratic difference, polarize first and use the small difference of scaled vectors and its derivative. The discount derivative adds \(i\), and \(\sup rM^4<1\) is more than sufficient. Uniform convergence yields the indicated partial and its continuity. The seed box can be taken the same for all large budgets by coercivity at the first \(K+1\) sites and the exact recurrence of §204. In the free case \(d=(w_K-w_0)/(1-\delta w_0/A)\) for competitive trials, so unbounded drift cannot evade that reduction. The reference value is attainable in the box independently of the noise width.
* **Lines 151–166.** The derivative of the rescaling includes both the derivative of the limiting factor and a discrepancy \(O(B|\delta|)\). The value discrepancy needed in this product is only \(O(|\delta|)\) in scaled units. Taking the differentials of an arbitrary value remainder here would be invalid. Comparison with the quadratic minimizer gives \(cx^2\le C|\delta|x+C\delta^2\), hence \(x=O(|\delta|)\), for every active vector. The derivative of the limiting scaled quadratic is uniformly Lipschitz in the seeds on the box. Its total derivative at the quadratic minimizer equals its fixed-seed partial. This proves the error bound on active slopes.
* **Lines 168–175.** At a minimizer of the tilted lower envelope, a touching active branch with negative derivative gives a lower value a little to its right, unless at the right endpoint. The opposite tilt works by moving to the left. Passing the strict tilt size down to the uniform bound gives the displayed secant estimate. Two such errors total \(o(1)\) in slope. As \(J<0\), the upper bound \(J/2+o(1)\) is eventually less than \(J/4<0\). Uniform convergence supplies opposite endpoint signs. A differentiated asymptotic series alone would not certify this conclusion.
* **Lines 178–183.** For \(B\to\infty\) use §106 on the positive band and §197 at common budget. The odd and even lists increase within each parity. Gaps to their next entries at the tie persist in a small fixed interval, hence the uniform relative equivalent separates all higher strides. For bounded \(B\) the leading competitors would have price excess \(o(p_N)\). The initial and terminal height pairs converge to the true limiting prefix pair and the stationary pair, respectively, by the tangent lower bounds. The recurrence for the physical polygons requires their vectors to be proportional after dividing out the discounts. At the limit the determinant has modulus \((\lambda^{-2}-q_\lambda)|X_{B+1}-X_B|\). Strict alternating signs at the initial sites follow because the order-reversing boundary map of §147 fixes \(q_\lambda\), and contact with \(q_\lambda\) would cause eternal stationarity, excluded by §75. At \(B=0\) the origin is fixed and the right coordinate alone suffices. Thus the determinant is nonzero.
* **Lines 185–204.** The center gap after normalization is \(O(|e|)\), so the strict secant estimate puts the unique zero within \(O(|e|)\). The logarithm uses the absolute height, and the sign is constant on the interval for each budget. Integrating the estimate of line 65, using smoothness of \(\mu'/\mu\), gives a logarithm \(N\eta\Delta+O(|\Delta|+N\Delta^2)\). Exponentiation costs \(O(N^2\Delta^2)\). These errors are \(O(|e|)\) since \(N^2|e|\to0\). The root equation has the factor \(1-N\eta\sigma_*e\) on the left since \(\mathcal C=-J\sigma_*\), so the next displacement has the stated positive sign. Differentiating \(b/a=\mu^{-1}+r\mu\) requires \(r'=-r\), and \((b/a)'=(b'-2a')/a\) only at the tie. The denominator is strictly positive. All derivatives here use full rate.
* **Lines 207–217.** In [moments92.py](../computations/moments92.py) the switch location derivative is \(s/[4(1+s)^2]\). The derivative of \(1-(1-r)l\) is \(-(1-r)l'-rl\), the switch weight derivative is \(-Wk'/k\), and the formula for \(\eta\) uses \(z=-\mu\). The signed inverse powers in the first two true height coefficients agree with the recurrence. The geometric moments cover \(i=K-1\) to \(K\) using the next period's drift count. The positive pivot condition is tested at each elimination. The output intervals in [moments92.log](../computations/moments92.log) imply all the broad numerical brackets in lines 19 and 26. Positivity of the constant is more robust than any of the last displayed digits.

## A stronger logarithmic estimate

To avoid the two uses of \(A\) in earlier sections, write \(\mathcal A(\lambda)=\lim \lvert y_j\rvert/\mu^j\) for the positive amplitude from §106, and let \(\alpha=(\log\mathcal A)'(\lambda_0)\). The centered log heights \(g_j=\log|y_j|-j\log\mu\) converge to \(\log\mathcal A\). By lines 54–68 their derivatives \(u_j=R_j-j\mu'/\mu\) have increments bounded by \(C(j+1)\mu^j\). An explicit summation gives
\[
  |u_\infty-u_j|\le C\mu^j\frac{1+j(1-\mu)}{(1-\mu)^2}.
\]
This estimate holds uniformly on a small closed band. Uniform convergence of the derivatives on its interior and pointwise convergence of \(g_j\) identify \(u_\infty=(\log\mathcal A)'\). One can extend the increment estimate to the initial sites by enlarging the constant, since all centered heights are nonzero. The Lean argument uses the supremum of \(\mu\) over a band for uniform convergence, and the exact local \(\mu\) at a single rate for the sharper bound.

For the next error order let \(h=\log|f|\) using the suffix function of §213. The derivative recurrence is
\[
 R_{j+1}=R_j+h_\lambda+h_x y_jR_j .
\]
Differentiate again for all sufficiently late sites. Smoothness in §212 and the chain rule give
\[
 R'_{j+1}=(1+h_x y_j)R'_j+
 h_{\lambda\lambda}+2h_{\lambda x}y_jR_j+
 (h_{xx}y_j^2+h_x y_j)R_j^2 .
\]
All suffix derivatives on the right are at \((\lambda,y_j)\). The additive term is uniformly bounded since \((j+1)^2\mu^j\) is bounded. The same product estimate yields \(R'_j=O(j+1)\). Subtracting \(h_{\lambda\lambda}(\lambda,0)=(\mu'/\mu)'\) from the increment gives an error \(O((j+1)^2\mu^j)\), hence \(\log\mathcal A\) has two continuous derivatives there as well. In particular one can Taylor-expand the **finite** logarithm using \(R'_N=O(N)\) and the sharper center estimate. For \(|\Delta|\le C_0|e|\),
\[
 \frac{\epsilon(\lambda_0+\Delta)}{e}
 =1+(N\eta+\alpha)\Delta+O(N^2e^2).
\]
Here \(e=y_N(\lambda_0)\) in full-rate notation. The center derivative error contributes \(O(N\mu_0^N|\Delta|)=O(Ne^2)\). The exponential contributes \(O(N^2e^2)\). No derivative of a price remainder enters.

## Contribution to the full second displacement

In the normalization of §217 write the optimized price gap as
\[
  \mathcal L(\lambda)+\mathcal C(\lambda)\epsilon+
  \mathcal D(\lambda)\epsilon^2+O(|\epsilon|^3).
\]
This is an additional quartic price input. Denote \(J=\mathcal L'(\lambda_0)\), \(L=\mathcal L''(\lambda_0)/2\), \(C_1=\mathcal C'(\lambda_0)\), \(D_0=\mathcal D(\lambda_0)\) and \(\sigma=-\mathcal C(\lambda_0)/J\). Assume smooth coefficients locally. With \(\Delta=\lambda_N-\lambda_0\), use Theorem 47 to replace \(\Delta\) by \(\sigma e+O(Ne^2)\) in all terms already of second order. Substituting the sharper log estimate in the zero equation gives
\[
 0=J(\Delta-\sigma e)+
 \left[L\sigma^2-J\sigma^2(N\eta+\alpha)+C_1\sigma+D_0\right]e^2
   +O(N^2|e|^3).
\]
Hence
\[
 \Delta=\sigma e+(N\eta\sigma^2+\tau)e^2+O(N^2|e|^3),
 \qquad
 \tau=\alpha\sigma^2-\frac{L\sigma^2+C_1\sigma+D_0}{J}.
\]
The \(\alpha\sigma^2\) term uses the log derivative of the positive mode amplitude. It is independent of the name used for the polygon offset. The shifted derivative in the cubic price is \(C_1\) of the **optimized** cubic coefficient, including the movement of its quadratic minimizer with the rate. If the quartic input has only a uniform \(o(\epsilon^2)\) remainder after normalization and appropriate coefficient continuity, the same formula holds with an \(o(e^2)\) final remainder.

## Independent slope diagnostic

To avoid a small finite-difference subtraction of two log amplitudes, I solved the linearized knot equations at the finite section with terminal value \(q_\lambda\). For \(K=(1-t)(x-c)+rt(y-c)+c e^{-\lambda t}\), \(c=\lambda^{-2}\), the fixed-height derivative at each simple switch is
\[
  K_\lambda=-c'(1-t+rt)-rt(y-c)+(c'-ct)e^{-\lambda t}.
\]
The right equation contribution divides out \(r\) **before** differentiation. The terminal tangent is \(q_\lambda'\), while the initial tangent is zero. The fixed zero of the first cell contributes zero to the free row. Positive-pivot tridiagonal elimination gives the height derivative at every retained site. Both 120- and 148-cell sections gave the following values at 107 decimal digits.

| Site | \( \lvert y_j\rvert/\mu^j \) | \(R_j-j\eta\) |
|---|---:|---:|
| 20 | 0.05625439631988450556 | −0.31753805788689043708 |
| 40 | 0.05625433605019516516 | −0.31754638821265845477 |
| 60 | 0.05625433604984096257 | −0.31754638830768369421 |
| 80 | 0.05625433604984096048 | −0.31754638830768452342 |
| 90 | 0.05625433604984096048 | −0.31754638830768452342 |

Centered differences of the finite log amplitudes with full-rate steps \(10^{-18}\) and \(10^{-22}\) agree to the digits shown. This calculation checks the sign and size of the term, with floating arithmetic and finite sections. It supplies no interval certificate. Reproduce the linearized solve from the package directory with mpmath and Python -B.

```python
from tiecheck91 import model,mp
mp.dps=107
def mu(lam):
    r,q,_=model(lam)
    l=1/(2*(1+mp.sqrt(r)))
    a=b=0
    for u in (l,l+mp.mpf('0.5')):
        w=2/abs((1-r)*(1/lam**2-q)-mp.exp(-lam*u)/lam)
        a+=w*u*(1-u)
        b+=w*((1-u)**2+r*u*u)
    return 2*a/(b+mp.sqrt(b*b-4*a*a*r))
lam=mp.findroot(lambda t: 1/mu(t)+mp.exp(-t)*mu(t)-2,(1,1.3))
eta=mp.diff(mu,lam)/mu(lam)
r,q,opt=model(lam)
qd=mp.diff(lambda t:model(t)[1],lam)
c=lam**(-2)
dc=-2*c/lam
def cell(x,y):
    def K(t):
        return (1-t)*(x-c)+r*t*(y-c)+c*mp.exp(-lam*t)
    def grad(t):
        return r*(y-c)-(x-c)-c*lam*mp.exp(-lam*t)
    u,v=[mp.findroot(K,mp.mpf(p),df=grad,solver='newton') for p in [0,1]]
    assert 0<=u<v<=1 and grad(u)<0<grad(v)
    a=b=g=P=Q=0
    for t in (u,v):
        w=2/abs(grad(t))
        H=-dc*(1-t+r*t)-r*t*(y-c)+(dc-c*t)*mp.exp(-lam*t)
        a+=w*(1-t)**2
        b+=w*t*(1-t)
        g+=w*t*t
        P+=w*(1-t)*H
        Q+=w*t*H
    return a,b,g,P,Q
for T in [120,148]:
    _,xs=opt(T,0,False,0)
    X=[mp.mpf(0)]+xs+[q]
    cells=[cell(x,y) for x,y in zip(X,X[1:])]
    D=[mp.mpf(0)]
    E=[mp.mpf(0)]
    for j in range(1,T):
        _,b,g,_,Q=cells[j-1]
        a,w,_,P,_=cells[j]
        pivot=a+r*g-b*D[-1]
        assert pivot>0
        D.append(r*w/pivot)
        E.append((-P-Q-b*E[-1])/pivot)
    xp=[mp.mpf(0)]*T+[qd]
    for j in reversed(range(1,T)):
        xp[j]=E[j]-D[j]*xp[j+1]
    for j in (20,40,60,80,90):
        A=abs(X[j]-q)/mu(lam)**j
        slope=(xp[j]-qd)/(X[j]-q)-j*eta
        print(T,j,mp.nstr(A,20),mp.nstr(slope,20))
```

## Formal scope

The eight declarations in [Orbit93.lean](../lean/Orbit93.lean) cover the signed finite log derivative, exact telescoping majorant and its limit, diameter control, existence of the limiting centered slope, and differentiation of a pointwise limit under the stated uniform increment bound on derivatives. The final two declarations check the displacement decomposition and convergence of the residual to \(\tau\) under explicit rate and price inputs. They permit any vanishing scaled price error and require \(N(\Delta/e-\sigma)\to0\), supplied here by Theorem 47. The analytic construction of the suffix, estimates for the increments, the full quartic input, and numerical diagnostics remain separate.

