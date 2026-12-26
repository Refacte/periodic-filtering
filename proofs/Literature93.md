# What can be deduced from earlier work

Assessment, 23 December 2026. This extends the [previous comparisons](Literature92.md) and [quadrature note](Classical92.md). The [public preprint](https://github.com/Refacte/periodic-filtering/releases/tag/v1.0.0) ends at Theorem 46. Theorems 47–48 are in the [later working draft](../paper/Crossing92.tex).

**The strongest new overlap is exact.** After the reduction of §§107–108 to an infinite quadratic problem, **both** leading price factors in §109 follow from classical Hardy space projection. This gives a short independent derivation. I found no prior result that performs the required uniform reduction or determines the surviving cubic difference, the alternating winners, the two finite boundaries, or the two-mode prefix gain in this model.

## 1. The precise overlap with filter identification

[Li, Lu, Mo and Chen, Theorem 16, equation (45), p. 12](https://arxiv.org/pdf/2512.21096#page=12) give the minimum **relative norm** error in approximating a single simple stable pole by a linear combination of distinct stable poles. It equals a product of pseudohyperbolic distances. The authors' Remark 8 points back to the earlier rational orthogonal basis literature. Their preprint preceded this one, with [version 4 in May 2026](https://arxiv.org/abs/2512.21096). For the repeated-pole case the older [García and Ross survey, Proposition 3.15 and §5](https://arxiv.org/pdf/1312.5018#page=13) supplies the needed rational spaces and [kernel projection formula](https://arxiv.org/pdf/1312.5018#page=18). These references strengthen the observation already made in [§126](../paper/Prior87.tex).

**Reduction.** Identify real square-summable right tails with their power series in \(H^2\), with variable \(x\). Use \(s=\sqrt r\), \(z=-\mu\), \(\xi=s\mu\), and \(U,\Omega\) as in [§106](../paper/Fixed87.tex). Let \(S^*\) delete the first coefficient and let \(T=I+\xi S^*\). Reflection eliminates the left square in §107. The remaining cost is exactly
\[
 U\big((1-\xi^2)|g_0|^2+\sum_{i\ge0}|g_{i+1}+\xi g_i|^2\big)=U\|Tg\|_2^2.
\]
Here \(g=Y-k_{-\xi}\), \(k_a(x)=(1-ax)^{-1}\) for real \(a\), \(Y_i=s^i w_i\), and \(w_{i+K}=w_i+d\). With prescribed multiplier, \(d=0\) and the space of \(Y\) is
\[
 \frac{\{\deg P<K\}}{1-(sx)^K}=\mathcal K_{\Theta_K},
 \qquad \Theta_K(x)=\frac{x^K-s^K}{1-s^Kx^K},
 \qquad \mathcal K_\Theta=H^2\ominus\Theta H^2,
\]
taking the real part of the coefficient space throughout. Freeing \(d\) adds \(d(sx)^K/[(1-(sx)^K)(1-sx)]\). The resulting space is \(\mathcal K_{\Theta_K b_s}\), \(b_s(x)=(x-s)/(1-sx)\), since its cleared numerators span all polynomials of degree at most \(K\) by evaluation at \(1/s\). This repeats the positive root \(s\).

The map \(T\) takes either model space onto itself by backward shift invariance and the convergent Neumann inverse. Also \(Tk_a=(1+\xi a)k_a\), and the squared distance of \(k_a\) from \(\mathcal K_\Theta\) is \(|\Theta(a)|^2/(1-a^2)\) since the projection onto \(\Theta H^2\) is \(\overline{\Theta(a)}\Theta k_a\). The rational coefficients are real by conjugation symmetry. Thus the minimum is
\[
 \Omega|\Theta(-\xi)|^2=
 \begin{cases}\Omega\pi_K^2&\text{prescribed},\\
 \Omega\pi_K^2\pi_1^2&\text{free}.\end{cases}
\]
The modulus square matters. The tangent problem loses the sign of the price difference at the leading tie. The nonlinear remainder in the paper is essential. This projection at fixed \(K\) does not supply the lower and upper estimates in a joint limit of arbitrary strides, rates, noise widths and prefix lengths.

## 2. Other close approaches

* **Signal processing with Peano kernels.** [Blair, 2008, pp. 1–2](https://www.imeko.org/publications/tc4-2008/IMEKO-TC4-2008-017.pdf) and [the journal treatment](https://doi.org/10.1016/j.csi.2010.06.002) explicitly separate the error contributed by filtering a signal and the residual noise. The initial discussion passes to continuous time under sufficiently dense sampling. [Blair, Luttman and Machorro, 2016](https://doi.org/10.1016/j.jmaa.2015.07.072) extend the kernel representation to functionals with exponential decay and give signal-processing applications. This should preclude a broad novelty claim for the representation on an infinite domain. The choice of taps and relative guarantees after subtracting the unavoidable noise remain distinct.
* **Causal splines.** [Nagahara and Yamamoto, Proposition 1](https://arxiv.org/pdf/1308.2737#page=7) give a closed-form causal IIR solution for delayed cubic spline interpolation with an optimal error exponential in the delay. This is particularly close to the alternating root in the [Hilbert comparison](Classical92.md). They optimize the \(H^\infty\) transfer error for reconstruction with a chosen delay. The present integer budget fixes the last free lag, and prices a curvature class via the absolute Peano integral.
* **Theorem 47.** The passage from active partials to the one-sided derivative of the optimized value is available directly from [Danskin's theorem, e.g. Oyama, Theorem 4.1](https://www.oyama.e.u-tokyo.ac.jp/notes/DiffSuppFuncEnv05.pdf#page=3), applied to the negative objective. Local Taylor expansions for discrete nonlinear optimal control and the stable-manifold method are also established tools, e.g. [Navasca, §§2.4 and 3](https://arxiv.org/pdf/math/0208240). What needs proving here is the uniform differentiated estimate despite the growing prefix, a free tail that can leave the local switch region, and a potentially nonunique minimizing parameter. The actual finite crossover and its \(N e^2\) term do not follow from an envelope theorem alone.
* **Theorem 48.** The half inverse-Hessian quadratic in the gradient is the standard local Newton decrease, see [Boyd and Vandenberghe, §9.5](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf). An instructive application outside filtering is [Binder, Luskin and Ortner](https://arxiv.org/abs/1605.05750) on correcting boundary effects in one-dimensional atomistic chains. The specific forcing at \(r^\ell\) and \((rz)^{2\ell}\), interaction with the moving true orbit, nonvanishing coefficient and uniform fifth-order control remain the content to emphasize. In particular an unspecified exponential localization rate is insufficient.
* **Probability metric.** [Context73](Context73.tex) already notes the second Zolotarev distance for a pair of targets. There is an exact signed-rule version. For the target probability \(\rho\) and signed affine-exact taps \(\beta=\beta^+-\beta^-\) of finite absolute second moment, set \(m=\|\beta^-\|_1\), \(P=(\rho+\beta^-)/(1+m)\), \(Q=\beta^+/(1+m)\). The two probabilities have equal means. The shifted risk is exactly \((1+m)Z_2(P,Q)+Dm\) by the dual definition with derivative Lipschitz bound one. Half-line tests extend affinely to the negative ray. By [Bołbotowski and Bouchitté, Theorem 3.1](https://arxiv.org/pdf/2511.00232#page=9), every such rule on a grid \(G\) costs at least \(\frac14\int\operatorname{dist}(x,G)^2\,d\rho(x)+Dm\), since \(Q\) is supported on \(G\). This gives an independent, generally coarse benchmark. [Martingale quantization](https://alea.impa.br/articles/v19/19-01.pdf) imposes additional order constraints. I found no comparison there of freely fitted geometric continuations.

I searched scholarly and general indexes with alternate formulations including optimal Laplace quadrature on a half-line, exponentially weighted lattice integration, Russian-language fixed-site quadrature, exponential smoothing, low-pass IIR approximation, causal spline reconstruction, Zolotarev projection and stop-loss discretization, orthogonal rational basis identification, discrete Bellman expansions and boundary correctors. Some sources, in particular the 2016 kernel article, were available through abstracts. The scan cannot establish priority. For the public manuscript I would retain the matched uniform relative bound and the common-lag minimax and parity comparisons as the principal claims, and explicitly credit the projection above.

## 3. Research consequence of the projection, for separate review

This section is an additional derivation. It concerns a different filter class. The result should be independently audited before inclusion in the paper. It uses the one-pole integer-grid setting of §§69–76, 106–109 and the smooth suffix map of §212. Classical antecedents for the intermediate steps include [Prony stability and confluent Vandermonde geometry](https://doi.org/10.1137/110836584) and [discrete \(h_2\) rational interpolation conditions](https://doi.org/10.1016/j.cam.2008.12.029). I have not established priority for the following combined asymptotic.

**A two-pole option.** Near \(\lambda_0\) permit a monic recurrence in the *unit* shift \(S\), \(P(S)\beta_j=0\) for \(j>B\), of degree at most two. Keep affine exactness and absolute second moments. Let \(L_B\) be the infimum of \(H-R\). For prescribed roots use \(r,rz\). In the free version allow every real polynomial of degree at most two, including the possibility of complex roots. This uses two seeds after \(B\), with last free lag \(B+2\). The stride-two architecture in the paper restricts the sum of the two roots to zero. The present architecture allows a second adjustable feedback coefficient.

For \(\delta=y_B,\ h=sz^2,\ \beta_{\rm orb}=\beta\) from §203, put
\[
 V=U\beta_{\rm orb}^2\frac{(1+\xi h)^2}{1-h^2},\qquad
 \rho_*=\frac{(h-s)(h+\xi)}{(1-sh)(1+\xi h)}.
\]
Then, for each fixed rate in a sufficiently small neighborhood and uniformly in \(D\ge0\),
\[
 \frac{L_B}{p_B\delta^4}\ \longrightarrow\
 \begin{cases} V\rho_*^2 &\text{prescribed roots},\\
 V\rho_*^4 &\text{free roots}.\end{cases}
\]
At the threshold these are approximately \(2.3487256551\) and \(0.09193762957\). The improvement is in the exponential rate as well as the constant compared with a fixed-stride single feedback term. At equal last lag, the denominator with one delayed term is structurally more restricted. This says nothing about equal arithmetic cost or equal exact state complexity across arbitrary hardware.

**More general form.** Take fixed degree \(d\ge1\), at a fixed rate near the crossing. Write \(F\) for the smooth centered suffix map and let \(\phi(v)=v+\gamma_2v^2+\cdots+\gamma_dv^d\) satisfy \(F(\phi(v))=\phi(zv)+O(v^{d+1})\). Successive coefficients exist uniquely since \(z^j\ne z\) for \(j\ge2\). Take \(\gamma_1=1\). Suppose \(\gamma_1,\ldots,\gamma_d\) are nonzero. Put \(\alpha_j=z^j\), \(h_j=s\alpha_j\). For prescribed poles \(r\alpha_0,\ldots,r\alpha_{d-1}\), or for arbitrary degree at most \(d\) in the unit shift, the corresponding formula is
\[
 \lim_{B\to\infty}\frac{L_B}{p_B\delta^{2d}}
 =U\gamma_d^2\frac{(1+\xi h_d)^2}{1-h_d^2}
    \prod_{j=0}^{d-1}
    \left(\frac{h_d-h_j}{1-h_j h_d}\right)^{2m},
 \qquad m=1\text{ prescribed},\quad m=2\text{ free}.
\]
For \(d=1\) this agrees with §106 at \(K=1\). For \(d=2\), §203 gives \(\gamma_2=\beta_{\rm orb}\). It is strictly negative at the tie and hence nearby. I make no nonvanishing claim for all higher coefficients.

**Proof.** Write \(A=\lambda^{-2}-q_\lambda>0\) and choose \(\phi(v)=\delta\) locally, so \(v/\delta\to1\). Define normalized polygon heights \(Y_i=\lambda^{-2}-X_{B+i}\). By local contraction of \(F\), the one-step residuals sum uniformly in \(i\ge0\), giving
\[
 Y_i=\sum_{j=0}^{d} C_j\alpha_j^i+O(|v|^{d+1}),\qquad
 C_0=A,\quad C_j=-\gamma_j v^j\quad(j\ge1).
\]
The polygon with physical heights \(p_{B+i}\widetilde Y_i\) inherits the tap recurrence starting at \(i=0\), by summing the future taps with their distances, and conversely taking second differences restores the tap recurrence starting at \(B+1\). After dividing the physical poles by \(r\), the normalized trial obeys a monic recurrence \(P\) of degree \(d\), padding lower degrees by zero roots. In this paragraph \(P\) denotes this rescaled polynomial.

Truncating at \(j=d-1\) gives a competitor costing \(O(p_B |v|^{2d})\) by the upper construction below. Restrict to that price scale. Section 76 gives \(\widetilde Y_i-Y_i=O(|v|^d)\) for each bounded \(i\). Apply \(P\) at \(i=0,\ldots,d-1\). The matrix \((\alpha_j^i)_{i,j<d}\) is fixed invertible, so
\[
 C_jP(\alpha_j)=O(|v|^d\|P\|)\qquad(j<d),
\]
using the coefficient norm. Monicity and interpolation give \(\|P\|\le C(1+\max_{j<d}|P(\alpha_j)|)\le C'(1+|v|\|P\|)\). Absorption proves boundedness and \(P\to\prod_{j<d}(x-\alpha_j)\). The roots are therefore eventually simple and real. Pair them with \(\alpha_j\) to get \(t_j=\alpha_j+O(|v|^{d-j})\) by factoring \(P(\alpha_j)\). In particular lower-degree padded polynomials cannot be competitive since none of the limiting roots vanishes.

Now write \(\widetilde Y_i=\sum_{j<d}\widetilde C_j t_j^i\). On the first \(d\) coordinates, replacing \(\alpha_j\) by \(t_j\) in the truncated true sum costs \(O(|v|^d)\), since each \(C_j=O(|v|^j)\). The perturbed Vandermonde inverse stays bounded, hence \(\widetilde C_j=C_j+O(|v|^d)\). Extract convergent subsequences of the scaled deviations \((\widetilde C_j-C_j)/v^d\) and \(C_j(t_j-\alpha_j)/v^d\). For each fixed \(i\), the resulting limits of \(s^i(\widetilde Y_i-Y_i)/v^d\) belong to
\[
 \gamma_d h_d^i+\operatorname{span}\{h_j^i,\ i h_j^i :0\le j<d\}.
\]
Omit the \(i h_j^i\) directions in the fixed case. The sign reversal from heights to polygon values leaves the quadratic form unchanged. Apply the finite-window lower bound and reflection of §107, rescaling by \(v^d\) instead of \(\delta\). All discarded cell remainders and the noise correction are nonnegative. The varying part of the displayed affine space is exactly the model space with inner factor \(\prod_{j<d} b_{h_j}^m\) by simple or double partial fractions. Applying the projection above to \(k_{h_d}\) proves the lower bound.

To attain any chosen limiting coefficients \(a_j h_j^i+b_j i h_j^i\), set
\[
 \widetilde C_j=C_j+a_j v^d,\qquad
 t_j=\alpha_j+b_j\alpha_j v^d/C_j .
\]
Take \(b_j=0\) for prescribed roots. The reflected left displacement is the actual seam displacement times \((rz)^\ell\) at distance \(\ell<B\), with the origin fixed. The true prefix stays uniformly interior off the origin and all these perturbations are \(O(|v|^d)\). Its scaled cell remainders are dominated after weighting by \(C(rz^2)^{\ell-1}\), including the cut cell using the fixed left coordinate. For any fixed \(M>1\) with \(rM^2<1\), the difference of powers estimate gives \(|\widetilde Y_i-Y_i|\le C|v|^d(1+i)M^i\) for large \(B\). At a mixed base near stationarity a global quadratic upper bound holds for the tangent remainder, using local smoothness and linear growth outside a fixed ball. Thus the right scaled sum passes to the limit as well.

Finally every interior tap from \(B+1\) onwards is
\[
 p_B\sum_{j<d}\widetilde C_j(1-rt_j)^2(rt_j)^{i-1},\qquad i\ge1.
\]
The \(j=0\) coefficient without \(p_B\) tends to \(A(1-r)^2>0\), its base \(rt_0\) is positive and strictly dominates the other moduli, and all other coefficients are \(O(|v|)\). Hence these taps stay positive even if a normalized tail eventually leaves the box. The seam and all earlier taps are positive by §70 and the small perturbations at \(B,B+1\). Exponential physical decay and the fixed origin give affine moments as in §109. This realizes the lower bound uniformly over noise widths.

**Checks.** Running the following after the [integer checker](../computations/moments92.py) in its own directory gives open intervals of width \(10^{-13}\), including \(-3.2406553333355<\beta_{\rm orb}<-3.2406553333354\).

```python
from moments92 import a,beta,z,r,show
s=r.sqrt()
xi=-s*z
U=s*a/(2*xi)
h=s*z**2
V=U*beta**2*(1+xi*h)**2/(1-h**2)
rho=((h-s)*(h+xi))/((1-h*s)*(1+h*xi))
show('beta',beta)
show('pole1',r)
show('pole2',r*z)
show('fixed',V*rho**2)
show('free',V*rho**4)
show('ratio',rho**2)
```

For an independent numerical diagnostic I used the original absolute cell objectives from [tiecheck91.py](../computations/tiecheck91.py), 86 decimal digits, a reference of length 117 and both competing costs through cell \(B+75\). The two fitted amplitudes start at \(A,-\delta\). Free normalized poles start at \(1,z\). The iteration uses the exact gradient and pulls back each cell Hessian through the coordinate Jacobian. It omits second derivatives of the parameterization as in a Gauss–Newton step. Reoptimizing all sites before the seam and the real pole parameters gave the following scaled excesses.

| \(B\) | Prescribed | Free |
|---:|---:|---:|
| 14 | 2.34875127342 | 0.091932779587 |
| 15 | 2.34871161380 | 0.091940284821 |
| 26 | 2.34872567370 | 0.091937626042 |
| 27 | 2.34872564486 | 0.091937631497 |
| 34 | 2.34872565522 | 0.091937629538 |
| 35 | 2.34872565498 | 0.091937629582 |

These finite sections check the limiting prediction only. They do not certify global finite minima or recurrence choices at any specific budget. For replication with mpmath, run this code in the same directory.

```python
from tiecheck91 import mp, model
mp.dps=86
lam=2*mp.findroot(lambda h:(1-mp.exp(-2*h))*(mp.exp(-2*h)+4*mp.exp(-h)-1)-h*mp.exp(-h)*(mp.exp(-2*h)+3),mp.mpf('.57'))
r,q,opt=model(lam)
_,ref=opt(117,0,False,0)
z=-1/(1+mp.sqrt(1-r))
c=1/lam**2
A=c-q
cell=dict(zip(opt.__code__.co_freevars,(v.cell_contents for v in opt.__closure__)))['cell']
def compare(B,free):
    m=B-1
    delta=ref[m]-q
    x=ref[:m]+[A,-delta]+([mp.mpf(1),z] if free else [])
    n=len(x)
    true=sum(r**j*cell(([0]+ref)[j],ref[j])[0] for j in range(B+76))
    for step in range(17):
        G=[mp.mpf(0)]*n
        L=[[mp.mpf(0)]*n for i in range(n)]
        def coord(j):
            if j==0:return mp.mpf(0),{}
            if j<B:return x[j-1],{j-1:1}
            t=j-B
            u,v=x[m:m+2]
            a,b=x[m+2:] if free else (1,z)
            d={m:a**t,m+1:b**t}
            if free:
                d[m+2]=t*a**(t-1)*u
                d[m+3]=t*b**(t-1)*v
            return c-u*a**t-v*b**t,{i:-y for i,y in d.items()}
        h=0
        for j in range(B+76):
            l,d=coord(j)
            v,e=coord(j+1)
            F,X,Y,XX,XY,YY=cell(l,v)
            w=r**j
            h+=w*F
            for i in set(d)|set(e):
                p=d.get(i,0)
                t=e.get(i,0)
                G[i]+=w*(X*p+Y*t)
                for k in set(d)|set(e):
                    L[i][k]+=w*((XX*p+XY*t)*d.get(k,0)+(XY*p+YY*t)*e.get(k,0))
        direction=mp.lu_solve(L,G)
        if max(map(abs,direction))<mp.mpf('1e-30'):
            return (h-true)/(r**B*delta**4),step
        x=[y-s for y,s in zip(x,direction)]
    raise ArithmeticError('iteration')
for B in [14,15,26,27,34,35]:
    print(B,*[(mp.nstr(a,12),b) for a,b in [compare(B,False),compare(B,True)]],flush=True)
```

