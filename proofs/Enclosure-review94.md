# Theorem 49. Audit of the orbit enclosure and the full displacement

Line numbers count blank lines in the unchanged [Quartic93.tex](../paper/Quartic93.tex), [Amplitude93.md](Amplitude93.md), [amplitude93.py](../computations/amplitude93.py), [jet93.py](../computations/jet93.py) and [finite93.py](../computations/finite93.py). Read the [previous proof of orbit regularity](../paper/Crossing92.tex) and the [seam scale](../paper/Tie91.tex) alongside these sources.

**Verdict.** I found no blocking defect. The argument needs the neighborhood of the simple stationary switches, the earlier existence and slope estimates for the changing minimizers, the fixed-seam correction of Theorem 48 and the inequality \(r<\mu\) on the chosen band. All are available. I checked the entire infinite continuation, including the first all-stationary derivative row. The calculations below also recover the second displacement directly from finite sections at six budgets using a different test of the constants. These finite sections are diagnostics. The certified bounds come from the analytic proof and the directed interval arithmetic.

## Analytic proof

* **Lines 5–33.** Here \(P_{N,K}\) is the excess in units \(p_N\), as in [Tie91](../paper/Tie91.tex) lines 5–8. The numerator in line 24 is stride two less stride one. Division by \(\epsilon^2\) is legitimate because the actual centered heights have alternating strict signs. The size of the remainder means an absolute estimate, uniform on a small fixed interval. Keep \(e=y_N(h_0)\) signed, with the argument \(h_0=\lambda_0/2\). All differentiations in the proof use \(\lambda\).
* **Lines 36–43.** I rederived the quartic from the local moving integral. Put \(v\) for the scalar displacement and \(t\) for distance from the old switch. The kernel is \(k t+Et^2/2-\lambda E t^3/6+v(\ell+jt)+O(t^4)\). The new zero is \(t=d v+b v^2+O(v^3)\) with \(d=-\ell/k\), \(kb+Ed^2/2+jd=0\). The switch contribution beyond the fixed-sign integral is \(-2\operatorname{sgn}(k)\) times the integral from 0 to this new zero. At degree four the unknown cubic location drops out by \(kd+\ell=0\). The primitive contributes \(kb^2/2+(Ed^2/2+jd)b-\lambda Ed^4/24\). Multiplication by the orientation factor yields \(|k|b^2+\operatorname{sgn}(k)\lambda Ed^4/12\), exactly line 40 including the signed \(k^3\). The two switches have opposite orientations.
* **Lines 45–53.** The centered row is the preceding right derivative divided by \(r\) plus the next left derivative. Its degree-three coefficient in the proposed conjugacy is \(\gamma(a/z^3+b+raz^3)+P_3(\alpha_1)+\beta DP(\alpha_1)[\alpha_2]\). There is no factor two on the mixed derivative as written. The characteristic roots are \(z\) and \(1/(rz)\). The substitution \(z^3\) is neither root. At row \(i\ge1\) the defect of the proposed whole suffix is at most \(C|v|^4\mu^{4(i-1)}\). Both endpoints of the interpolation have the same prescribed boundary and tend to stationarity in supremum norm as \(v\to0\). The average derivative then differs in operator norm by \(o(1)\) from the invertible constant tridiagonal derivative. Use a Neumann series about that derivative for the \(c_0\) estimate. Invertibility of each derivative separately would be insufficient to justify inversion of the average.
* **Lines 55–63.** The scalar inverse is \(v=\delta-\beta\delta^2+(2\beta^2-\gamma)\delta^3+O(\delta^4)\). Composing at \(x_i v\) yields \(c_i=\gamma(x_i^3-x_i)-2\beta^2(x_i^2-x_i)\). For backward conversion only one or two inverse steps are taken, with nonzero derivative \(z\), on a small neighborhood entered by every late suffix.
* **Lines 66–79.** Expand the tangent remainder of each homogeneous part separately. The quadratic gives \(DQ(H)[Z]+Q(J_1)\) at order four. The cubic gives \(D_1\mathcal T_T(X_1,H)[X_2]+D_2\mathcal T_T(X_1,H)[J_1]\). The quartic uses only \((X_1,H)\). The quadratic has no dependence at all on the true base after tangent subtraction, ruling out a term involving \(c_i\) through that base. The displacement itself still depends on \(c_i\).
* **Lines 81–99.** On the left the reflected displacement is exactly linear in \(\delta\) up to the fixed-origin cut. On the right use \(v=1-\delta d/A\) in \(\delta(v^n w_j+d\sum_{k<n}v^k)\). The sum of the second binomial coefficients is \(\binom n3\). This produces the positive signs in \(s_i\), including the term cubic in \(d\). For the last cell in a period its second coordinate uses \(j=0\) of the next period. The case \(K=1\) wraps at every cell.
* **Lines 102–109.** With \(m=B-l\) the backward error series is bounded by \(C\mu^{4m-1}\sum_{k\ge0}\mu^{3k}\). On the compact band the constant absorbs \(1/\mu\) and \(1/(1-\mu^3)\). Cubic truncation of the scalar inverse after backward scaling costs at most \(C|\delta|^3\mu^{-l}\), hence at most \(C\eta_l^3\). Only late physical sites enter this argument.
* **Lines 111–121.** Taylor-expand the integrated Hessian through degree two. Each discarded product has two displacement factors. On the reflected side the base error can cost \(C\eta_l^3 |V|^2\) per cell, which after weighting sums with ratio \(r/\mu\). Merely knowing \(r<1\) would leave a gap. The fixed early cells have bounded local quadratic tangent remainders in the varied coordinates, including the first cell with left endpoint frozen. The omitted polynomial tails are bounded as in line 119 because the order-three terms have at most one inverse-power base factor and the fourth order at most two. Every displayed tail is \(O(|\delta|^4 r^B)=O(|\delta|^5)\). One cannot replace a finite weighted sum involving \(\eta_l^2\) by an infinite one if its geometric ratio exceeds one.
* **Lines 123–124.** Fix \(M>1\) with \(\sup r M^5<1\). The exact scaled parameter is eventually in \([-M,M]\). Taylor's theorem on the power and the sum of powers gives the order-four error with \((1+i)^4M^i\). A trial may encounter a double switch far out, but all derivatives used here are local at the true base. For \(|V|\) above a small fixed radius, global linear growth and the quartic polynomial suffice to bound the discarded terms by \(C(|X|+|V|)^3|V|^2\). On inserting the polynomial data put \(U_i=(1+i)^4 M^i\). Each degree-\(k\) polynomial replacement costs at most \(C|\delta|^{k+3}U_i^k\) for \(2\le k\le4\). The remaining powers of \(\delta\) of degree five or more have at most four such factors. This justifies the common \(C|\delta|^5 U_i^5\) bound, including large \(i\). The coefficient sums and their fixed-order rate partials are uniformly convergent. No differentiated remainder is needed.
* **Lines 127–148.** First minimize with the seam and tail fixed. Theorem 48 gives precisely the saving \(\delta^4\mathcal G\) in \(p_B\) units. Uniform positivity of the taps is supplied by §214 for the optimizing prefix and the exact continuation. Then use §217 to restrict active parameters to \(\theta_0+\delta h\) with bounded \(h\). The quadratic term gives \(\tfrac12 h^\top H_Qh\), the cubic term gives \(g_C^\top h\) and the quartic need only be evaluated at \(\theta_0\). Its motion costs order five. The positive Hessian and the enlarged box admit \(h=-H_Q^{-1}g_C\). This proves the value to the asserted precision without any smooth selection of optimizing drifts.
* **Lines 150–156.** The factor \(p_B/p_N=r^{-K}\) multiplies the entire polynomial. In the fourth coefficient the quadratic contributes \(y^2+2xc\), the cubic \(3x^2y\), and the quartic \(x^4\). For the two fixed values of \(K\), \(|\delta|\asymp|\epsilon|\). Their signs differ for \(K=1\). The conversion preserves both lower coefficients of §208 and gives a normalized cubic-order error.
* **Lines 159–172.** Differentiate the finite logarithm, use summable uniform increments and the convergence of the values to differentiate the limiting log amplitude. The remainder after site \(N\) in the derivative is bounded by \(C\mu^N(1+N(1-\mu))/(1-\mu)^2\). With \(h=\log |f|\) from §213 the next derivative satisfies \(R'_{j+1}=(1+h_x y_j)R'_j+h_{\lambda\lambda}+2h_{\lambda x}y_jR_j+(h_{xx}y_j^2+h_x y_j)R_j^2\). The product of the absolute multiplicative bounds is bounded and the additive bound is \(O(1)\), hence \(R'_N=O(N+1)\).
* **Lines 174–188.** Taylor's theorem on the finite logarithm gives an additive error \(O(N|e|^2)\) before exponentiation, including the derivative-tail error times \(\Delta\). Exponentiation adds \(O(N^2|e|^2)\) inside the ratio. Using the signed \(e\) and \(D_3=-J\sigma_*\) gives a positive multiplier of \(\alpha\sigma_*^2\) in \(\tau_*\). The second rate coefficient of \(D_2\) is \(D_2''/2\), and the first derivative of \(D_3\) includes the rate dependence of the quadratic optimizer. Every use of \(\Delta=\sigma_*e+O(Ne^2)\) in the second-order terms costs at most \(O(N^2|e|^3)\).

## Infinite orbit and interval arithmetic

* **Quartic93 lines 191–192, Amplitude93 lines 10–46, amplitude93.py lines 10–75.** The fixed-rate sign interval and §198 identify the same root as the separate bracket in the moment program. In \(F=1-(1-r)l\), \(F'=-rl-(1-r)l'\). The positive term from \(-F'/F\) occurs in \(A'\). The \(\mu\) derivative follows by differentiating \(b/a=1/\mu+r\mu\) with \(r'=-r\). Each right derivative of the cell has already been divided by \(r\) in the hat equation. Thus there is no extra derivative of the leading \(r\) in the right integral. At fixed \(t,X\) the derivative of the kernel is \(2c(1-t+rt-e^{-\lambda t})/\lambda-rt(y-c)-ct e^{-\lambda t}\), as implemented. At zero only the right hat contributes to the free row and its factor \(u=0\) annihilates the fixed switch. The nonmoving left endpoint has no free row.
* **Amplitude93 lines 48–72, amplitude93.py lines 78–107.** Site 184 is the first exact stationary proposal. Row 184 still involves the last proposed coordinate, so checking it alone could miss a limiting row. The code constructs sites 0 through 186 and checks all rows 1 through 185, including the all-stationary triple. The product interval for that triple covers independent perturbations of all three coordinates. With the margin \(b_i-a_i-c_i>3\), \(b_i<16\), the scaled residual map has row norm below \(13/16\). Its image is in the ball since \(13/16+1/16<1\). Componentwise continuity and the stationary equation preserve the required limit. Convexity identifies the fixed point with the unrestricted optimizer and strict local cell curvature at that point excludes a second bounded optimizer by interpolation. The linearized map is bounded below by 3 in supremum norm, either by the same contraction argument or by taking near-maximal coordinates. This justifies the full sensitivity residual comparison even though the trial vector \(V\) tends to the possibly nonzero \(q'\). Its tridiagonal solve is used only to obtain a proposal. Both the vector and the derivative equations use the stationary derivative on the continuation. Subtract \(q'\) once at site 100 to obtain the centered derivative.
* **Quartic93 lines 194–198, Amplitude93 lines 74–112, amplitude93.py lines 109–116.** The argument now holds centered variables fixed, so the kernel is \((1-t)(\xi_1-A)+rt(\xi_2-A)+ce^{-\lambda t}\). Reusing the preceding fixed-\(X\) partial would fail here. The crude bounds \(1<\lambda<2\), \(r<.318\), \(|A'|<2\), \(0<A<1\) give the partial estimates in the note by direct differentiation. With slope modulus at least \(0.1\), the mixed bounds for \(u,k\) are \(10(1+80+960)=10410<11000\) and \(1+10+1600+11000=12611<13000\). For \(w=2/|k|\) the mixed bound is 6,824,000. Applying the product rule to at most four switch terms gives \(4(2400+20\cdot20)=11200\), \(4(17600+20\cdot161)=83280\), and \(4(7000000+2400\cdot161+17600\cdot20+20\cdot23620)=32843200\), all below the asserted bounds. The common rectangle for both incident pairs is valid because the interval calculation takes independent extrema for the separate terms.
* **Quartic93 lines 200–206, Amplitude93 lines 114–135.** Let \(S_i=\sup_{j\ge i}|y_j|\). The row bound gives \(S_i\le(7.4/10.9)\max(|y_{i-1}|,S_i)\). For nonzero \(S_i\) this implies the consecutive ratio bound. A zero coordinate propagates forward, then backward by positivity of the left coefficient. This contradicts the certified lower bound at \(J=100\). The sign follows from \(b_i+c_i y_{i+1}/y_i>0\). For the centered derivative, use the actual rows and the partial derivative of the centered equation with \(\dot g(\lambda,0)=0\). The proposed supersolution has margin \((10.9\cdot.9-5.6-1.8\cdot.9^2)2\cdot10^{-22}=5.504\cdot10^{-22}>1.2\cdot10^{-22}\). Taking a supremum of the positive part of the excess closes the comparison since the row ratio is below one.
* **Quartic93 lines 209–220, Amplitude93 lines 137–175.** The ratio recurrence uses the averaged rows, distinct from the actual rows in the sensitivity comparison. The denominator of \(H\) exceeds 9.1, hence \(H_t\le5.6\cdot1.8/9.1^2<.122\). All first and second derivatives are below one in modulus, including \(H_{ct}\) with the mixed denominator derivative. The geometric recurrence multiplier gives \(2.4\cdot10^{-23}/(1-.2\cdot.7)<3\cdot10^{-23}\). For the total coefficient derivative the two contributions are \(2\cdot10^{-20}\) and \(4\cdot10^{-18}\). The stationary argument derivatives cost at most \(300001\cdot5.4\cdot10^{-23}\). Adding \(3\cdot4.02\cdot10^{-18}\) gives \(2.8260054\cdot10^{-17}<3\cdot10^{-17}\). The derivative-tail transfer gives \(3\cdot10^{-17}/(1-.2\cdot.9)<4\cdot10^{-17}\), with the terminal term vanishing by the bounded ratio derivative from §213. The total logarithmic pad is bounded by \(8.889\cdot10^{-16}<10^{-15}\). The finite interval for \(R_{100}-100\eta\) has width below \(5.08\cdot10^{-16}\). After padding, both endpoints are still strictly interior to the stated enclosure.
* **finite93.py lines 10–65 and 67–110.** Products round the extrema of the four endpoint products outwards. Reciprocal uses the decreasing branch on either side of zero with strict sign separation. Squaring intervals by multiplication can widen an interval but still encloses the square. Integer square roots in the companion programs multiply by the scale before taking the floor. The degree-100 Taylor bound is \(2^{101}/101!\), less than one scale unit, and accumulated flooring contributes less than eight more units on the verified range. The bracket signs establish both simple switches by strict convexity independently of Newton iteration. When the origin is frozen the first root is imposed exactly, and the second verified by signs. The same mutable model is used for slopes immediately after each cell setup. No intervening setup changes the pair.

I obtained stricter margins on the supplied inputs. The code below loads an instrumented copy in memory and checks the new inequalities with outward rounding. Run it from the package directory with Python and the standard library.

```python
from pathlib import Path
from finite93 import mag,lt,R
env={"__file__":"amplitude93.py","__name__":"test"}
source=Path("amplitude93.py").read_text()
exec(source.replace("return slopeJ.pad(S//10**15)","return locals()"),env)
v=env['proof']()
V=v['V']
for *_,e in v['base'][1:]:
    lt(mag(e),R(384,10**51))
for i,(a,b,c,f,_) in enumerate(v['box'][1:],1):
    lt(R(3096,1000),b-a-c)
    lt(b,R(13304,1000))
    lt(mag(a*V[i-1]+b*V[i]+c*V[i+1]+f),R(114,10**45))
print('PASS')
```

## Quartic price arithmetic

* **Quartic93 lines 222–227, jet93.py lines 5–78.** The triple for a jet is \((f,f',f''/2)\). Its multiplication, inverse, square root and exponential follow by equating powers of the rate increment, including the half in the exponential. The stationarity formulas use \(s=e^{-\lambda/2}\) and \(r=s^2\), with the full derivative of each. The slope signs and nonzero denominators are checked. All scalar coefficients of the bivariate polynomials are jets.
* **Lines 80–122.** The linear forms are \(\ell,H=E\ell/(3k^2)-j/k,M=E\ell/(2k^2)-j/k\). Removing the positive weight gives \(T=\ell^2 H\) and \(W=\ell^2 M^2+\lambda E\ell^4/(12k^3)\). The units \((0,1/r)\), \((1,0)\) take the correct derivatives of the adjacent cells. Polarizing the quadratic row via \((P(x+y)-P(x-y))/2\) gives the mixed derivative. In the gain, the homogeneous term with base \(\sigma=rz\) sets the seam correction to zero. In \(\tfrac12\langle w,Hw\rangle_r\) the neighboring product has factor \(av\) for the second base \(v\), since the lower and upper diagonals are paired after shifting one index. The factor \(uv/(r-uv)\) sums from index 1. These denominators are nonzero by \(|uv|<r\).
* **Lines 124–153.** The function called pi returns \(\pi_K^2\). The leading drift and the extra seed for \(K=2\) match §207 with \(z=-\mu\). All are rate jets, retaining movement of the optimizer. The additional drift coordinate has index \(K\) only when free. The differential of \(v_i\) is \(-n(d\,dw+(w+(n-1)d)\,dd)/A\). For the left cell the second endpoint has left-side displacement data, even at the seam, as required.
* **Lines 154–176.** The left variables have values \(X=z^{-n}, Z=(rz)^n\) for \(n=l-1\). Every surviving term contains at least two reflected factors. Discount gives \(r^{-1}\sum_{n\ge0}(z^{-i}(rz)^j/r)^n\). On the right \(X=z^{nK}\) and \(Z=n\). The sum of \(X^i Z^j\) has factor \(r^l\) times \((v\partial_v)^j(1-v)^{-1}\) at \(v=r^Kz^{iK}\). Orders \(0,\ldots,4\) and the endpoint advancing a wrap are present. Exact zero jets alone are skipped.
* **Lines 177–197.** With scalar forms \(x,h\) for the base and displacement, the cubic tangent term is \(h^2(H_h+H_x)+2hxH_h\). Its first perturbation appears in lines 184–185 and the parameter derivative in lines 193–194. For the quartic square, subtracting its tangent gives \(h^2(M_h+M_x)^2+2hx(M_h^2+2M_hM_x)+x^2M_h^2\). The residual of the pure fourth power is \(h^2(h^2+4hx+6x^2)\). The Hessian of the quadratic uses the factor two.
* **Lines 198–235.** Outward Gauss–Jordan elimination tests each pivot and computes \(g_C^\top H_Q^{-1}g_C/2\) only at the central rate. Thus the derivative slots of the returned quartic do not in general represent rate derivatives of the optimized quartic. The caller only takes its constant slot. The formula for the last substitution uses the half second derivative of \(D_2\) directly and the full first derivative of \(D_3\). Section 198 supplies the exact tie independently of the zero-containment test. The threshold bracket in this code is distinct from the amplitude program's bracket but both isolate the same positive root.

## Adversarial tests

I ran the two proof calculations locally and tested twelve independent changes in memory. All twelve caused arithmetic rejection. These include a change at the last nonstationary proposal, an incorrect sensitivity continuation, deliberate order changes and a wrong geometric moment. A widened pad is also rejected since it cannot verify the same strict interval. Successful rejection is a test of sensitivity to these particular errors. It cannot establish general correctness of the program.

```python
from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout
mutations=[
 ("amplitude93.py","V=[R(0)]*(B+1)+[dq]*3","V=[R(0)]*(B+4)"),
 ("amplitude93.py","X=[R(0)]+[y.pad","Y[183]+=R(1,10**48)\n    X=[R(0)]+[y.pad"),
 ("amplitude93.py","for i,(aa,bb,cc,rhs,_) in enumerate","V[100]+=R(1,10**43)\n    for i,(aa,bb,cc,rhs,_) in enumerate"),
 ("amplitude93.py","dy=V[J].pad(S//10**43)-dq","dy=V[J].pad(S//10**43)"),
 ("amplitude93.py","dA=A*(-2/L-l-L*dl+(r*l","dA=A*(-2/L-l-L*dl+(-r*l"),
 ("amplitude93.py","return slopeJ.pad(S//10**15)","return slopeJ.pad(2*S//10**15)"),
 ("jet93.py","k,j=divmod(i,K);w=theta[j];n=Z+k","k,j=divmod(i,K);w=theta[j];n=Z"),
 ("jet93.py","(n-2)*d**3/6","(n-2)*d**3/3"),
 ("jet93.py","A.b*shift**2","2*A.b*shift**2"),
 ("jet93.py","v)*u*v/(r-u*v)","u+v)*u*v/(r-u*v)"),
 ("jet93.py","1+11*q+11*q*q+q**3","1+11*q+10*q*q+q**3"),
 ("jet93.py","F+beta*mixed(alpha,alpha2)","F-beta*mixed(alpha,alpha2)")]
for i,(path,f,g) in enumerate(mutations,1):
    src=Path(path).read_text()
    if src.count(f)!=1: raise ValueError(i)
    try:
        with redirect_stdout(StringIO()):
            exec(compile(src.replace(f,g),path,'exec'),{'__file__':path,'__name__':'__main__'})
    except ArithmeticError: print(i,'rejected')
    else: print(i,'UNDETECTED')
```

## Direct diagnostic from finite prices

A cross-check that does not evaluate any quartic coefficient or amplitude derivative uses the two directly minimized finite-section costs at \(\lambda=\lambda_0+\sigma_* e+(N\eta\sigma_*^2+c)e^2\) for \(c=0,200\). Compute the gap divided by \(\lambda r^N e^4\) and name the two values \(a,b\). Their secant in \(c\) has zero \(200a/(a-b)\), predicted to approach \(\tau_*\). I used the leading shift from the quadratic and cubic jets, the displayed digits of \(\eta\) from [quartic93.log](../computations/quartic93.log), and the original cell minimization of [tiecheck91.py](../computations/tiecheck91.py). The computation uses 165 decimal digits and a common cutoff of 210 cells beyond each budget.

| \(N\) | Prescribed secant zero | Free secant zero |
|---:|---:|---:|
| 36 | 97.576158024497956 | 105.397000936623137 |
| 37 | 97.575989921109212 | 105.396968752996748 |
| 56 | 97.576051506508301 | 105.396980531389051 |
| 57 | 97.576051504150116 | 105.396980530946934 |
| 76 | 97.576051505003609 | 105.396980531106881 |
| 77 | 97.576051505003583 | 105.396980531106876 |

At the last two budgets the slopes agree with \(-49.55106999565255\) and \(-27.34104998734271\), respectively by convention. This is an empirical test of both parities. The optimization is local and truncated. It does not prove any finite-budget decision or a cutoff. For reproduction use mpmath.

```python
from tiecheck91 import mp,model
from jet93 import J,prices
from finite93 import I,S
mp.dps=165
H=mp.findroot(lambda h: (1-mp.exp(-2*h))*(mp.exp(-2*h)+4*mp.exp(-h)-1)-h*mp.exp(-h)*(mp.exp(-2*h)+3),mp.mpf("0.57"))
L=2*H
r,q,ref=model(L)
_,seed=ref(194,0,False,0)
Z=J(I(int(S*L),int(S*L)+1),1)
for mode in [False,True]:
    Q,C,_=prices(Z,1,mode)
    A,B,_=prices(Z,2,mode)
    sig=-(B-C).a/(A-Q).d
    sig=mp.mpf(sig.mid())/S
    eta=mp.mpf("0.36582834434512779519")
    for N in [36,37,56,57,76,77]:
        e=seed[N-1]-q
        def gap(c):
            lam=L+sig*e+(N*eta*sig**2+c)*e**2
            R,_,opt=model(lam)
            a,b=[opt(N,k,mode,210,seed)[0] for k in (1,2)]
            return (b-a)/(lam*R**N*e**4)
        a,b=gap(0),gap(200)
        print(mode,N,mp.nstr(200*a/(a-b),21),mp.nstr((b-a)/200,16),flush=True)
```

## A consequence for three independent feedback terms

The third coefficient of the spatial conjugacy in line 50 is strictly positive at the threshold. The integer check below gives
\[
 -3.2406553334<\beta<-3.2406553333,\qquad
 43.7376341191<\gamma<43.7376341192 .
\]
Thus the first three nonconstant coefficients are all nonzero at the tie and on some open neighborhood by continuity. For the degree-three expression in the [independent-feedback proposal](Literature93.md), the same computation gives prescribed and free factors in \((11.6276376366,11.6276376367)\) and \((0.0148079514,0.0148079515)\). This evaluates that expression in units \(p_B y_B^6\). Its interpretation as an asymptotic optimum requires the separate recurrence argument.

```python
from jet93 import J,orbit_params,rates,show
from finite93 import R,I,threshold,pos
l=1147479794811413773671267222328878208852
a=R(l,10**39);b=R(l+1,10**39)
pos(threshold(a));pos(-threshold(b))
L=J(I(a.l,b.h),1)
r,A,z,sig,_,_,_,_,beta,gamma=orbit_params(L)
show("beta",beta.a);show("gamma",gamma.a)
s=(L/2).negexp()
xi=-s*z
h=s*z**3
_,_,_,a,b,_=rates(L)
U=s*a/(2*xi)
V=U*gamma**2*(1+xi*h)**2/(1-h**2)
rho=J(1)
for i in range(3):
    t=s*z**i
    rho=rho*((h-t)/(1-h*t))
show("fixed d=3",(V*rho**2).a);show("free d=3",(V*rho**4).a)
```
