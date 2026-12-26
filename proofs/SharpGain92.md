# Sharp gain from reoptimizing the prefix

Supplement to the [line review of Theorem 45](Prefix-review92.md), edition 92. The result below sharpens [§205](../paper/Tie91.tex) for a fixed trial seam. Its proof uses the analytic inputs listed below. The weighted gain estimate has a Lean component. The asymptotic coefficient and fifth-order remainder here are paper calculations, with separate directed-interval arithmetic and a numerical diagnostic.

## Statement

Work in the one-pole integer model on a sufficiently small closed rate interval around the tie. Take the true normalized orbit \(X_j\), stationary height \(q\), and \(y_j=X_j-q\). Set
\[
 \delta=y_B,\quad d_0=|\delta|,\quad z=-\mu,\quad \sigma=rz,\qquad
 p_j=\lambda r^j .
\]
Here \(d_0\) measures the seam error and is unrelated to the drift. Use the \(a,b,ra\) of §203, the three derivatives of the centered hat equation. In particular \(a+bz+ra z^2=0\). Fix the trial seam at \(X_B+\delta e=q+\delta(1+e)\) with \(e\) in a bounded real interval. At site \(B-l\) the reference is \(X_{B-l}+\delta e\sigma^l\) for \(0\le l<B\). The origin stays zero.

Let \(F_B(x)\) be the prefix price divided by **\(p_B\)** after changing the reference by \(x_l\) at \(B-l\), \(1\le l<B\). The seam and origin do not vary. Thus for the resulting heights \(Y\),
\[
 F_B(x)=\sum_{l=1}^B r^{-l}L(Y_{B-l},Y_{B-l+1}).
\]
This is the unpenalized prefix integral. The claim is
\[
 \boxed{\displaystyle
 F_B(0)-\min_x F_B(x)
      =\delta^4\,\mathcal G(e)+O(d_0^5).}
\]
The error is uniform on the indicated band and bounded seam set. The coefficient depends on the current rate. It is strictly positive at every nonzero \(e\) on a sufficiently small band, and the gain vanishes identically when \(e=0\). Therefore the fourth order in §205 is sharp even for the four seams selected by the leading quadratic optimization at the crossing.

With bounded seeds and drift, extending the reference by the same tail as in §§204–207 gives the same saving in total price after multiplying by \(p_B\), uniformly over nonnegative noise widths. Indeed both the reference and the minimizing prefix have positive taps for large \(B\), as checked below. The formula compares two prefixes at a common seam and fixed tail. Reoptimizing the seam, the other seed or the multiplier involves additional terms at fourth order.

## Formula

Use the homogeneous cubic \(T\) of §203 and its partial derivatives. Define the homogeneous quadratic in three arguments
\[
 P(x,y,w)=T_2(x,y)/r+T_1(y,w),\qquad
 \alpha=(1/z,1,z),\quad \kappa=(\sigma,1,1/\sigma).
\]
Here \(P\) is local notation, distinct from the orbit map and normalized prices. Put
\[
 U=DP(\alpha)[\kappa],\quad V=P(\kappa),\qquad
 (c_1,\rho_1)=(eU,r),\quad (c_2,\rho_2)=(e^2 V,\sigma^2).
\]
The use of \(U\) here is also local. For \(\rho>0\) set
\[
 D(\rho)=a\rho+b+ra/\rho,\qquad
 J(s,t)=\frac{st}{r-st}\quad (|st|<r).
\]
Then
\[
 \boxed{\displaystyle
 \mathcal G(e)=\frac12\sum_{i,j=1}^2
  c_i c_j\,\frac{J(\rho_i,\rho_j)-J(\rho_i,\sigma)}{D(\rho_j)} .}
\]
In particular the coefficient is a polynomial in \(e\), starting at degree two. The \(1/2\) is the saving from minimizing a linear plus half-Hessian quadratic.

## Proof and uniformity

**Inputs.** From §§70, 75, 106, 147 and 203–205 use \(d_0\asymp\mu^B\), the backwards linearization on lines 69–73, uniform mixed-cell smoothness with the origin fixed, and the uniform lower curvature justified in the line review. Shrink the closed interval to ensure
\[
 0<r<\mu<1,\qquad \sup r/\mu<1 .
\]
This is possible since at the crossing \(r<1/3\) and \(\mu>1/2\). The argument uses this extra gap. It does not require \(r<\mu^2\), which fails at the tie.

**First variation.** Write \(\langle\cdot,\cdot\rangle_B\) for the inner product with weights \(r^{-l}\) at \(1\le l<B\). The weighted gradient component \(g_l\) at the reference is the hat equation at site \(B-l\). Define
\[
 \eta_l=d_0\mu^{-l},\qquad
 \gamma_l=c_1 r^l+c_2\sigma^{2l}.
\]
Uniformly in the free sites,
\[
   g_l=\delta^2\gamma_l+O(d_0^2r^l\eta_l).                       \tag{1}
\]
To see it, first take \(j=B-l\) after a fixed initial segment, and order the three neighboring heights by increasing physical site. Their true centered triple is
\[
 X=\delta z^{-l}\alpha+O(\eta_l^2),
\]
and the reference displacement triple is \(h=\delta e\sigma^l\kappa\). The hat equation has linear part \((a,b,ra)\), quadratic part \(P\), and a remainder with derivative \(O(|X|^2)\) near zero. Subtract its value at the true triple. The linear part annihilates \(h\) by \(a\sigma^2+b\sigma+ra=0\). The two remaining leading terms are
\[
 DP(\delta z^{-l}\alpha)[h]=\delta^2 e r^l U,\qquad
 P(h)=\delta^2 e^2\sigma^{2l} V .
\]
In particular \(U=P(\alpha+\kappa)-P(\alpha)-P(\kappa)\) already contains the mixed factor two. The error from replacing \(X\) by its linear approximation and from differencing the nonlinear remainder is \(O(\eta_l^2 |h|)=O(d_0^2 r^l\eta_l)\). For the finitely many earlier \(j\) we have \(\eta_l\asymp \mu^j\) uniformly bounded below. The original gradient envelope \(O(d_0^2r^l)\) suffices there. This includes the omitted origin displacement, with the first cell differentiated only in its right endpoint.

**Inverting the limiting Hessian.** For \(l\ge1\) and \(w_0=0\), the stationary Hessian acts in the weighted metric by
\[
 (Hw)_l=a w_{l+1}+b w_l+ra w_{l-1}.
\]
The coefficient of \(w_{l+1}\) is \(a\) because that neighbor lies toward the origin. Define
\[
 w_l=\sum_{i=1}^2 c_i\,\frac{\rho_i^l-\sigma^l}{D(\rho_i)}.
\]
Then \(w_0=0\), \(Hw=\gamma\) and \(|w_l|\le C r^l\). Each denominator is positive. Substituting each positive geometric sequence in the row gives the multiplier \(D(\rho)\), while the signed geometric sequence is annihilated. The difference enforces exactly the fixed seam condition. In particular no arbitrary homogeneous solution is needed.

**Corrected trial.** Keep \(w_l\) only for \(1\le l<B\) and write \(w^{(B)}\) for that vector. On the segment \(x=-t\delta^2 w^{(B)}\), \(0\le t\le1\), the weighted Hessian satisfies
\[
   (\nabla^2 F_B(x)w^{(B)})_l=\gamma_l+O(r^l\eta_l).           \tag{2}
\]
For late physical sites this follows by comparing the row coefficients to the stationary ones. The centered triple is \(O(\eta_l)\), and the largest neighboring entry of \(w\) is \(O(r^l)\) since \(r\) stays bounded away from zero. At early physical sites boundedness suffices again. The truncated entry \(w_B=O(r^B)\) in the last row costs \(O(r^{B-1}\eta_{B-1})\), included in (2).

Two sums control all errors.
\[
 \sum_{l=1}^{B-1}r^l\eta_l=O(d_0),\qquad
 \sum_{l=1}^{B-1}r^l\eta_l^2=O(d_0).
\]
The first follows from the strict bound on \(r/\mu\), the second from uniform boundedness of \(\eta_l\). Replacing the second estimate by \(O(d_0^2)\) via an infinite geometric sum would be invalid here.

Integrating (2) in \(t\) and using (1) shows that the weighted gradient along the segment equals \((1-t)\delta^2\gamma_l+O(d_0^2r^l\eta_l)\) componentwise. Hence the saving at the corrected trial is
\[
 \begin{aligned}
 F_B(0)-F_B(-\delta^2w^{(B)})
   &=\frac{\delta^4}{2}\sum_{l=1}^{B-1}r^{-l}\gamma_l w_l
       +O(d_0^5)\\
   &=\frac{\delta^4}{2}\sum_{l\ge1}r^{-l}\gamma_l w_l
       +O(d_0^5).
 \end{aligned}
\]
The omitted series costs \(O(d_0^4r^B)=O(d_0^5)\) because \(r<\mu\). At \(t=1\) the squared gradient norm is bounded by \(C d_0^4\sum_l r^l\eta_l^2=O(d_0^5)\). The correction has norm \(O(d_0^2)\), so a ball of half the original radius around it has the same uniform lower curvature. The square completion and radial convexity argument of §205 bounds all further saving by a constant times this squared gradient norm. Finally, summing \(\sum_{l\ge1}r^{-l}(st)^l=J(s,t)\) gives the formula.

**Positivity.** The stationary cell Hessian is positive definite. Summing its cell inequalities for finitely supported vectors vanishing at the seam gives \(\langle w,Hw\rangle\ge c\|w\|^2\) for a fixed \(c>0\) in the infinite weighted norm. Truncations converge for the explicit \(w\) above, and \(H\) is bounded since each shift is bounded for these geometric weights. Therefore \(2\mathcal G=\langle w,Hw\rangle>0\) whenever \(\gamma\ne0\). At the crossing the interval check below gives \(U\ne0\), which persists by continuity on a small band. For \(e\ne0\), \(r^{-l}\gamma_l\to eU\) since \(\sigma^2/r<1\). For \(e=0\) the true orbit already minimizes the fixed-seam problem.

**Feasibility.** The closed-ball argument from §205 gives a minimizing prefix, and every minimizing change relative to the original reference has norm \(O(d_0^2)\) by the improving-point estimate. In particular all its coordinates are uniformly small. With a fixed tail from bounded seeds and drift, the same box and recurrence argument as in §207 gives positive taps for the minimizer, reference and corrected trial. The unpenalized minimum attains the penalized conditional infimum too.

## Directed checks and attack on the normalization

At the crossing \(r<1/3\) and \(\mu>1/2\) are checked in [tie91.py](../computations/tie91.py). The following additional checks were run with its integer interval operators. The strict lower endpoints in the table are truncated downwards. Each upper endpoint is larger by \(10^{-6}\).

| Leading seed selection | \(K\) | Strict lower bound on \(\mathcal G\) | Strict upper bound |
|---|---:|---:|---:|
| Prescribed | 1 | 272.080281 | 272.080282 |
| Prescribed | 2 | 2.402698 | 2.402699 |
| Free | 1 | 81.792560 | 81.792561 |
| Free | 2 | 0.730627 | 0.730628 |

Run this block from the directory containing tie91.py using Python with the flags `-B -S`. Importing that file reruns the existing checks. The symbol iz there means \(1/z\). The hat equation takes a partial derivative of the cubic at each incident pair, obtained by applying dc to the corresponding coordinate vector.

```python
from tie91 import (dc,iz,r,z,pi2,a,b,inside,R)
def P(x,y,w):
    return dc(x,y,0,1)/r + dc(y,w,1,0)
sig = r*z
V = P(sig,1,iz/r)
U = P(iz+sig,2,z+iz/r) - P(iz,1,z) - V
inside(V,R(75),R(76))
inside(U,R(-228),R(-227))
def corr(u,v):
    return u*v/(r-u*v)
for free,K,n in [(False,1,272080281),(False,2,2402698),
                 (True,1,81792560),(True,2,730627)]:
    e = -pi2(K)*(pi2(1) if free else R(1))
    terms = [(e*U,r),(e**2*V,sig**2)]
    G = sum(i*j*(corr(u,v)-corr(u,sig))/(a*v+b+r*a/v)
            for i,u in terms for j,v in terms)/2
    inside(G,R(n,10**6),R(n+1,10**6))
    print('PASS',free,K,n,'< 10^6 G <',n+1)
```

As an independent numerical test, I used the unconstrained 104-cell solve in [tiecheck91.py](../computations/tiecheck91.py) with terminal \(q\) at 88 decimal digits. For each \(B\) I held the seam at \(X_B+\delta e\) and solved the \(B-1\) original hat equations directly by multivariate Newton iteration starting at the reference. For each cell with switch positions \(u<v\), the row contributions were \(1/2-2(v-u)+v^2-u^2\) and \(r(1/2-v^2+u^2)\). Pricing the two prefixes by direct primitive integration, the tested ratio was
\[
 \frac{\sum_{j=0}^{B-1}r^j(L^{\rm ref}_j-L^{\rm opt}_j)}{r^B\delta^4}.
\]
The factor \(\lambda\) cancels. The kernel roots and integral evaluations in this second stage used no cubic expansion or limiting Hessian.

| \(B\) | Prescribed 1 | Prescribed 2 | Free 1 | Free 2 |
|---:|---:|---:|---:|---:|
| 18 | 272.08118572 | 2.402701884 | 81.79276096 | 0.730628554 |
| 19 | 272.07978780 | 2.402696283 | 81.79245156 | 0.730626952 |
| 32 | 272.08028137 | 2.402698254 | 81.79256070 | 0.730627516 |
| 33 | 272.08028106 | 2.402698253 | 81.79256063 | 0.730627515 |

These finite-section runs are diagnostics. They agree with the limiting coefficients on both parities and test the half factor, orientation of the stationary row, and weights at the seam. They do not certify global numerical error or an effective budget.

For direct replication, run the block below with mpmath on the Python import path and tiecheck91.py in the current directory. The unrounded output carries extra digits.

```python
from tiecheck91 import model,mp
mp.dps=88
lam=2*mp.findroot(lambda h:(1-mp.exp(-2*h))*(mp.exp(-2*h)+4*mp.exp(-h)-1)-h*mp.exp(-h)*(mp.exp(-2*h)+3),mp.mpf('.57'))
r,q,opt=model(lam)
_,xs=opt(104,0,False,0)
X=[mp.mpf(0)]+xs
z=-1/(1+mp.sqrt(1-r))
def pi(K):return r**K*(1-z**K)**2/(1-(r*z)**K)**2
def cell(x,y):
    A=x-1/lam**2
    B=r*(y-1/lam**2)-A
    def g(t):return A+B*t+mp.exp(-lam*t)/lam**2
    def d(t):return B-mp.exp(-lam*t)/lam
    def S(t):return A*t+B*t*t/2-mp.exp(-lam*t)/lam**3
    u=0 if not x else mp.findroot(g,0,df=d,solver='newton')
    v=mp.findroot(g,1,df=d,solver='newton')
    assert 0<=u<v<=1
    C=S(1)-S(0)-2*(S(v)-S(u))
    L=mp.mpf('.5')-2*(v-u)+v*v-u*u
    R=r*(mp.mpf('.5')-v*v+u*u)
    return C,L,R
def test(B,e):
    delta=X[B]-q
    seam=q+delta*(1+e)
    ref=[0]+[X[i]+delta*e*(r*z)**(B-i) for i in range(1,B)]+[seam]
    def D(*x):
        Y=[0]+list(x)+[seam]
        C=[cell(Y[i],Y[i+1]) for i in range(B)]
        return [C[i][1]+C[i-1][2]/r for i in range(1,B)]
    def price(Y):
        return sum(r**i*cell(Y[i],Y[i+1])[0] for i in range(B))
    y=mp.findroot(D,ref[1:-1],tol=mp.mpf('1e-51'))
    return (price(ref)-price([0]+list(y)+[seam]))/(r**B*delta**4)
for B in [18,19,32,33]:
    print(B,*[mp.nstr(test(B,-pi(K)*(pi(1) if fr else 1)),13) for fr in (False,True) for K in (1,2)],flush=True)
```
