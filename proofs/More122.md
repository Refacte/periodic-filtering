# The 429 samples through order 252 and a sharp stopping point

Supplement to [Window122.tex](../paper/Window122.tex). The extension is conditional on the same analytic and physical premises. Its numerical inequalities can be replayed by the Python block at the end. The current 18-slot reader retains its original tolerances. No finer grid or physical signs are asserted here.

## Statement

Use \(r=2^{-12}\), \(w=\epsilon/r\), \(a=4096(6381510)10^{-12}\), \(N=429\) and the normalization \(X_n,m_k\) in Section 659, \(n=k+1\). Suppose every real and imaginary coordinate of the finite stripped correction on this circle has absolute error at most \(\delta=1.02\cdot10^{-p}\), with conjugation used. Then ordinary Fourier extraction, exact trial and gauge addition certify all scaled readouts from 229 through the indicated last order with error below .00054, including the error from the infinite end. Actual computation must also enclose normalization, gauge and arithmetic uncertainty.

| \(p\) | Last order \(n\) | Maximum error below | Worst error at \(n+1\) exceeds in the disk class |
|---:|---:|---:|---:|
| 1106 | 246 | .000335 | .476 |
| 1110 | 247 | .000426 | .603 |
| 1114 | 248 | .00053955 | .762 |
| 1119 | 249 | .0000682 | .095 |
| 1123 | 250 | .0000857 | .120 |
| 1127 | 251 | .000108 | .149 |
| 1131 | 252 | .000251 | .000593 |

The last column concerns the following distinct information problem. Observe a function in Section 650's real-coefficient disk class of cap \(B=2\cdot10^{-55}\), with coordinatewise errors as above. Even if the four large-circle observations and **all lower coefficients** are supplied exactly, no estimator guarantees the accuracy .00054 for the next slot multiplied by \(m_n\). Any other contributions may be held fixed. The example at order 253 works **even with all 429 values exact**. Thus this is an exact stopping point for that tolerance in the stated information class. The stationary equations could contain additional information. The lower bound does not bar physical sign decisions with larger margins.

## 1. A tighter spatial bound and the degree check

For \(j\ge J=2450\) put \(a_j=rJ/j\), the varying jet radius. Take any position of norm below three at \(r\). For a time ball \(\|v-j\|\le d j\) write
\[
 z=(1+d)2450/4095,\qquad u=z/4,\qquad C=\sqrt{u/\tan u}.
\]
We have \(\|hv\|\le z\) since \(j\|h\|\le2450/4095\). In Section 592 write the time equation after factoring \(v=j(1+(v-j)/j)\). Section 621 gives displacement bounded by
\[
 3+2\left(\log j-\log(1-d)+2u-\log\frac{\sin(2u)}{2u}\right).
\]
The absolute series costs are dimension independent. Indeed the even and odd parts of \(E(i z)^{-1/2}\), with \(E(x)=(e^x-1)/x\), are \(C\) and \(-iu/C\). The nonconstant even coefficients of \(C\) are negative and the coefficients of \(1/C\) are nonnegative by the proof of Section 616. Thus the absolute sum for the inverse square root is \(2-C+u/C\). The logarithm sum follows by integrating the series of \(1-x\cot x\). Consequently
\[
 \sqrt j\,\|s_j\|_{a_j}\le \frac{2-C+u/C}{\sqrt{1-d}}.
\]
With \(d=.01\) the displacement at \(J\) is below 19.263, hence below \(dJ\). Its derivative in \(j\) is \(2/j<d\). The last spatial bound is below **1.162**. The time gain \(2(1.162)^2/J<.0012\) proves contraction on the smaller ball. Its root is the old root by inclusion and uniqueness. For the independent comparison at \(j\ge M=21000\) one can use \(d=.002\), giving displacement below 23.539 at \(M\), derivative below \(d\), and the spatial constant **1.156**. This latter constant is used only for the free residual beyond \(M\).

Now let \(228\le K\le251\). In Section 659 replace the exponent 42 by \(320-33-251=36\), still satisfying \(36(j-10)>10j\). The dyadic remainder test requires \(K+1<320-8\), which holds. Keep all transfer constants and the original \(F_{641}\) tube unchanged. In the comparison with \(F_{2001}\) at \(j\ge M\), use the bound for \(s_j\) in the *current* norm in the independent-disk residual. The shifted argument remains covered by the earlier estimates. With \(c=1.162\) or \(1.156\) define
\[
 W_j(c)=10^9j\big(c/(.0259\sqrt j)\big)^{2002},\qquad
 \eta_K(c)=(M/J)^{K+33}W_M(c).
\]
The framed residual forcing costs at most \(.0006 W_j(c)/j\). Propagating \(10^{-4}W_{j+1}(c)\) costs at most \((1-10/j)10^{-4}W_j(c)\) since \(W_j(c)\) is proportional to \(j^{-1000}\). Subtract this improved barrier and take positive parts. The remote datum is only \(O(j^{-320})\), but multiplication by \((j/M)^{K+33}\) still takes it to zero. Thus for the exact degree-2001 initialization the discrepancy in the constant frame at \(J\) costs at most \(9\cdot10^{-4}\eta_K(c)\). There is no extra analytic initialization error here. Evaluation errors are paid separately at the sample points.

In Sections 660–661 the bound \(2(K+1)1.5\cdot10^{10}/.81<10^{13}\) and the discrepancy contraction still hold. Thus in slot \(k\), taking \(K=k\), either
\[
 10^{-4}m_k\,9L_k(88008)\eta_k(1.162)
 \quad\text{or}\quad
 m_k\,9L_k(88008)\eta_k(1.156)
\]
bounds the scaled cutoff error. The second formula charges the *full* barrier, giving an independent check without relying on the spare \(10^{-4}\). At \(k=251\) the two prices are below \(2.13\cdot10^{-7}\) and \(6.72\cdot10^{-8}\). The uniform estimate \(1.187\) without refinement would not justify this conclusion.

## 2. Real coordinate errors on an odd grid

Let \(m=N/\gcd(N,k)\). Taking the real part of the Fourier coefficient gives noise charge at most
\[
 \frac{m_k\delta}{a^k}
 \frac1m\sum_{\ell=0}^{m-1}
 \big(|\cos(2\pi\ell/m)|+|\sin(2\pi\ell/m)|\big)
 =\frac{m_k\delta}{a^k}\,\frac{\cot(\pi/(4m))}{m}
 \le\frac{4m_k\delta}{\pi a^k}.
\]
Indeed \(m\) is odd, so the angles modulo \(\pi\) permute \(\pi\ell/m\). Summing the sines gives \(\cot(\pi/(2m))\), and pairing the reflected cosines gives \(1+2\sum_{\ell=1}^{(m-1)/2}\cos(\pi\ell/m)=\csc(\pi/(2m))\). The bound remains valid for the folded observations because conjugate nodes have the same absolute weights. It is tighter than simply adding two coordinate radii. In particular this improvement matters at \(p=1114\).

Use the cutoff above, the alias term \(m_k B a^N/(1-a^N)\), and this error estimate. At \(k=251\) and \(p=1131\) the alias term is below .00011659 and the noise term below .00013379. The checker tests every row and every included slot. Arithmetic in a reader is still to be enclosed. For heterogeneous coordinate bounds take the actual weighted sum before division by \(N a^k\). Replacing an unverified point by zero with the full cap is generally much more expensive.

## 3. Obstructions even after retaining lower coefficients

First improve only the slack of the reference solution in the larger class. From Section 650 and the actual inputs of [radius121.py](../computations/radius121.py), set
\[
 o=4\cdot10^{-66}+2^{-229}10^6+10^{-69},\qquad
 j_0=4\cdot10^{-66}+2^{-229}10^6+10^{-60}.
\]
The full finite correction satisfies
\[
 \|P\|_\infty\le(77000000+4.008)o+88008j_0<1.78\cdot10^{-55}.
\]
This leaves \(2.2\cdot10^{-56}\) to spend against the cap \(B\) of Section 650. The sharper numerical slack matters in the last row. Let \(A_4\) be the four-factor Blaschke product of Theorem 209, so \(|A_4(0)|=.6144^4\).

For the first six rows take \(k=n\), one slot beyond the asserted window, and set
\[
 P_\pm(w)=P(w)\ \pm\ \delta a^{-k} w^k A_4(w).
\]
The perturbation has norm at most \(2.2\cdot10^{-56}\) in each case. It preserves reality, the four larger samples and the exact coefficients through \(k-1\). At every small-circle node its modulus is at most \(\delta\). Thus the true finite values of \(P\) are feasible common data in the coordinate error model. The two scaled coefficients are separated by \(2m_k\delta a^{-k}.6144^4\). Half their separation gives the first six lower bounds, for arbitrary estimators.

For the last row take \(k=252\) and replace the perturbation by
\[
 2.2\cdot10^{-56} w^{252} A_4(w)
       \frac{w^{429}-a^{429}}{1-a^{429}w^{429}} .
\]
This real rational perturbation has the same norm allowance and vanishes at every node of **both** sets. Half the scaled separation is \(2.2\cdot10^{-56}m_{252}.6144^4 a^{429}>.000593\). All coefficients through 251 remain fixed.

The first six lower bounds are worst-case statements. There is also a version for actual printed intervals in the current format if all proofs and serialization checks pass. The true point differs from the computed interval value by less than \(1.38\cdot10^{-1108}\) in each coordinate by the first row of the residual table below. Each serialized interval encloses the computed ball enlarged by \(10^{-1107}\). It therefore encloses the true value plus or minus \(8\cdot10^{-1108}\). For slot 246 the first witness with this smaller allowance gives an ambiguity above .037 even inside such intervals, provided one uses only those printed intervals and the other stipulated information. This does not preclude a physical sign conclusion with a larger margin, or a conclusion from more detailed residual data.

## 4. Residual requirements and what is already certified

For \(G=4.68\cdot10^{10}\) retain the trajectory estimates of Sections 627 and 654. Use the small-disk value 560 only where the refined transfer bound has been established uniformly along the comparison segments. Let the raw fold, raw regular and terminal state error tests use \(10^{-f},10^{-u},10^{-v}\), respectively. The last is the state input at \(M\), including the time and chart errors. Keep the branch and solution-ball checks. Use
\[
 d_J=9G(4\cdot10^{-v}+2(M-J)10^{1-u}),\quad
 d_O=3000\cdot10^{-u},\quad d_F=10^{-f}.
\]
The terminal discrepancy and local residuals can be separated here because the former appears once with frame cost four and the latter at each solve with inverse cost two. Equivalently, when \(v\ge u-1\) the common tolerance \(10^{1-u}\) suffices. The projected error bound is
\[
   88000d_J+77000000d_O+4.008d_F+8\max(d_J,d_O,d_F).
\]
Keep the maximum even when reducing \(G\) makes the terminal contribution smaller than the fold contribution.

| \(G\) | \(f\) | \(u\) | \(v\) | Projection error below |
|---:|---:|---:|---:|---:|
| \(4.68\cdot10^{10}\) | 1120 | 1130 | 1150 | \(1.38\cdot10^{-1108}\) |
| 560 | 1120 | 1130 | 1150 | \(1.65\cdot10^{-1116}\) |
| \(4.68\cdot10^{10}\) | 1135 | 1154 | 1150 | \(1.54\cdot10^{-1132}\) |
| \(4.68\cdot10^{10}\) | 1135 | 1154 | 1153 | \(1.39\cdot10^{-1132}\) |
| 560 | 1137 | 1150 | 1150 | \(2.85\cdot10^{-1136}\) |

A simple future test uses the fourth row with the old transfer estimate. Keep the higher precision time solve and the degree-2001 chart. Require actual acceptance at the indicated tighter tolerances. Enlarge each coordinate ball by \(10^{-1131}\), print with sufficient precision, check that rereading contains the computed ball enlarged by \(2\cdot10^{-1132}\), and require the reread radius below \(1.02\cdot10^{-1131}\). For a node with any failure, recompute or charge the actual wider interval. A bound on the internal arithmetic alone cannot reduce an existing printed radius. The new tolerance schedule and upper rows beyond 246 are conditional calculations.

## 5. Reproducible numerical inequalities

The following standalone checks use python-flint with assertions enabled. They test the explicit constants, without sampling new points.

```python
from flint import arb as B,ctx
from math import factorial
ctx.dps=130
J,M=2450,21000
cap=B('2e-55')
a=B('6381510e-12')*4096
for d,N,c in [(B('.01'),J,'1.162'),(B('.002'),M,'1.156')]:
    z=(1+d)*J/4095
    u=z/4
    C=(u/u.tan()).sqrt()
    assert (2-C+u/C)/(1-d).sqrt()<B(c)
    assert 3+2*(B(N).log()-(1-d).log()+2*u-((2*u).sin()/(2*u)).log())<N*d
    assert B(2)/N<d and 2*B('1.162')**2/J<B('.0012')
assert 320-8>252 and (320-33-251)*(J-10)>10*J
assert 2*252*B('1.5e10')/B('.81')<B('1e13')
def weight(k):
    return (2*B.pi()**2*4096)**k/(factorial(k-3)*227*226*B('4503063780.4878928094','1e-8'))
def cutoff(k,c):
    eta=(B(M)/J)**(k+33)*10**9*M*(B(c)/(B('.0259')*B(M).sqrt()))**2002
    assert 9*eta<B('1e-56') and 18*eta*B('1e13')<B('1e-600')
    return weight(k)*2*(k+1)*9*88008/B('.81')*eta
o=B('4e-66')+B(2)**-229*10**6+B('1e-69')
j=B('4e-66')+B(2)**-229*10**6+B('1e-60')
assert (77000000+B('4.008'))*o+88008*j<B('1.78e-55')
assert weight(246)*B('8e-1108')/a**246*B('.6144')**4>B('.037')
rows=[(1106,'.000335','.476'),(1110,'.000426','.603'),(1114,'.00053955','.762'),
      (1119,'.0000682','.095'),(1123,'.0000857','.120'),(1127,'.000108','.149'),
      (1131,'.000251','.000593')]
for n,(p,upper,lower) in enumerate(rows,246):
    d=B('1.02')*B(10)**(-p)
    for k in range(228,n):
        alias=weight(k)*cap*a**429/(1-a**429)
        noise=weight(k)*d*4/B.pi()/a**k
        c1=cutoff(k,'1.162')*B('1e-4')
        c2=cutoff(k,'1.156')
        assert c1<B('2.13e-7') and c2<B('6.72e-8')
        assert alias<B('.00011659')
        if k==251:assert noise<B('.00013379')
        assert alias+noise+max(c1,c2)<B(upper)<B('.00054')
    if n<252:
        s=d/a**n
        assert s<B('2.2e-56')
    else:s=B('2.2e-56')*a**429
    obs=s*B('.6144')**4*weight(n)
    assert obs>B(lower)>B('.00054')
    print(n,p,(alias+noise+max(c1,c2)).str(9),obs.str(9))
G=B('4.68e10')
for g,f,u,v,b in [(G,1120,1130,1150,'1.38e-1108'),(560,1120,1130,1150,'1.65e-1116'),
                  (G,1135,1154,1150,'1.54e-1132'),(G,1135,1154,1153,'1.39e-1132'),
                  (560,1137,1150,1150,'2.85e-1136')]:
    t=9*g*(4*B(10)**(-v)+2*(M-J)*B(10)**(1-u))
    w=3000*B(10)**(-u)
    y=B(10)**(-f)
    price=88000*t+8*max(t,w,y)+77000000*w+B('4.008')*y
    assert price<B(b)
    print(f,u,v,price.str(8))
```
