# Audit of the finite hierarchy and critical two-pole law

Working review, 23 December 2026 UTC. Line references count blank lines in [OrderTests94.tex](../paper/OrderTests94.tex), [orders94.py](../computations/orders94.py) and [Double94.tex](../paper/Double94.tex). I found no blocking error in either Theorem 54 or Theorem 55. The finite comparison can be strengthened. The critical calculation also has a separate proof of the two projection constants by scalar polynomials on each parity.

## Theorem 54

* **TeX 1–21.** The recurrence at order \(d\) starts with the taps at lag \(B+1=N-d+1\). Its first predicted tap is at lag \(N+1\). All comparisons use the same last free lag and price \(H-R\). An order test requires an upper bound for a prescribed design and a lower bound against *every* order-\((d-1)\) competitor at its own seam. No minimizer or nesting claim is necessary. In particular the final strict comparison is between prescribed six and unrestricted five, and the first is against a scalar multiplier at **any** stride. An improvement of the excess by these factors does not imply the same factors on total risk.
* **TeX 23–28 and Python 22–26, 69–83.** The amplitude test certifies the infinite orbit from the first input record. The second use of the same stationary formula is valid. The comparison uses \(X_i\) enclosed with radius \(10^{-48}\), including the stationary continuation from site 184 and an exactly fixed origin. The matrix lower bound on each cell \(1,\ldots,m\) is \(\operatorname{diag}(12/5,0)+I/50\). The interval box in [finite93.py](../computations/finite93.py) pads both coordinates, including site \(m+1\) in the final cell. The smallest discount in the sum is \(p_m\). First exit from a box costs \(p_m\rho^2/100\) by the integral Taylor formula and convexity along a ray. If there is no exit, summing the left-coordinate estimates costs at least \((6/5)\sum_{i=1}^m p_i u_i^2\). Tangent cancellation is legitimate under the absolute second moment since the weighted sum of absolute polygon values is bounded by \(\sum_j j(j+1)|\beta_j|/2\) using physical, unnormalized values. In particular a growing *normalized* trial causes no hidden boundary contribution. The nonnegative noise penalty is dropped only for a lower bound.
* **TeX 30–37 and Python 84–94.** The scalar tap relation implies the same multiplicative relation for the future polygon at indices \(B,B+1\), giving determinant zero even for a zero tail. At \(K=1\), \(N=B+1\), so the first product becomes a square. Its two factors must both be counted. At \(B=0\) the fixed coordinate contributes exactly zero displacement. The preliminary threshold comparison uses \((6/5)(9\cdot10^{-9})^2<\rho^2/100\). Each true factor has modulus below \(0.9\). A change bounded by \(9\cdot10^{-9}\) keeps each modulus below one and changes the two products in total by at most \(4\varepsilon\). Squaring to compare intervals is valid since the lower endpoint of the squared determinant is required to be strictly positive.
* **TeX 39–53 and Python 8–20, 95–102.** The normalized characteristic polynomial \(P\) is obtained from the physical polynomial by substituting \(rx\) and dividing by the leading power of \(r\). Absolute moments justify shifting the tap sums. A lower degree may be padded by zeros. The vector \(P_j/t^j\) is nonzero and annihilated by the scaled trial matrix. The input midpoint is rounded down by at most one \(10^{-108}\) unit, safely inside the stated \(2\cdot10^{-48}\) margin. The code computes a symmetric rational matrix and \(\|M^{-1}\|_F^2\) by exact elimination with every pivot tested. Scaling by \(t=563/1000\) requires \(t^2<r\), which is checked. The largest site index is \(N+d\le31\). Each antidiagonal has at most \(n=d+1\) coordinates. Therefore the squared error bound with factors \(11/10\) and \(11\) and the checked reciprocal test exclude singularity. The rational \(L\) uses the lower endpoint of the site discount. This proves an infimum at least \(L\), sufficient for the strict gaps.
* **TeX 55–64 and Python 40–66.** The recurrence is applied to \(X\) as well as \(Z\) since a root equals one. The coefficient loop inserts \(x-t\) in ascending order. The list length and indexing of the coefficients imply that the first recurrence uses precisely the \(d\) entries from \(B\) to \(N-1\). The Lagrange projectors at 160 act on the trial ordinates after subtraction of the stationary constant. Each factor acts as \((S-v)/(t-v)\). The identity test in the loop skips the selected object from the same list, and the code requires one residual coordinate and strictly separated evaluated factors. The sum of absolute modal amplitudes below \(10^{-3}\) controls every later site because all normalized roots have modulus at most one. The uniform coordinate bounds give strict tap positivity by the explicit origin and interior formulas in §70. Geometrically decaying physical heights give the two moments and zero noise penalty.
* **TeX 66–73 and Python 27–38, 51–55, 67, 103–113.** The right incident diagonal, after dividing by the next site discount, contains \(t\) in place of \(rt\). It is correctly carried forward by the variable *prev*. At the origin the first root is fixed and contributes zero to the right coordinate. The last endpoint contribution for site 184 is included. Each half-Hessian upper bound encloses the whole trial segment. On cells \(i\ge184\) both actual and trial heights are bounded in \([0,1]\) by the orbit and modal tests. The absolute integral is Lipschitz in the two endpoints and the tangent remainder is bounded by twice that Lipschitz estimate, hence the tail allowance four suffices. The site weights in the program are powers of the discount before multiplying once by \(\lambda\). The comparison against the preceding lower constant uses its downward-rounded endpoint, preserving strictness.

I reran the original order checker, the critical Gram test and the six guard tests. They reproduce the saved outputs. The old failure of a proposed 0.51 ratio concerns the particular original bound. It poses no obstruction to the stronger comparison below.

## A sharper finite test

The following strict upper bounds follow by the independent replay below.

| Last lag | \(P_2^*/S_N\) | \(P_3^*/F_2\) | \(P_4^*/F_3\) | \(P_5^*/F_4\) | \(P_6^*/F_5\) |
|---|---:|---:|---:|---:|---:|
| 24 | \(1.21\cdot10^{-12}\) | \(3.67\cdot10^{-9}\) | \(8.12\cdot10^{-8}\) | \(1.64\cdot10^{-4}\) | \(0.097\) |
| 25 | \(3.61\cdot10^{-13}\) | \(1.10\cdot10^{-9}\) | \(2.44\cdot10^{-8}\) | \(4.90\cdot10^{-5}\) | \(0.029\) |

**Scalar lower bound.** In §254 use \(\epsilon=10^{-6}\). Either the price is at least \((6/5)p_{N+1}\epsilon^2\) or all relevant sites are within \(\epsilon\) by the preceding curvature estimate. For each occurrence of a varying index \(j\) in the determinant add the modulus of its partner plus \(\epsilon\) to \(c_j\), retaining repeated occurrences and skipping the fixed origin. Along the segment \(|\partial_j\Delta|\le c_j\). Weighted Cauchy–Schwarz gives the lower bound \((6/5)\Delta^2/(\sum c_j^2/p_j)\) in the latter case. Take the minimum of these bounds over all scalar choices and the first threshold. This gives \(S_{24}>3.4\cdot10^{-27}\) and \(S_{25}>3.2\cdot10^{-28}\).

**Structured matrix test.** Put \(C=M^{-1}\), \(K=\sum_i(\sum_j|C_{ij}|)^2\), \(w_l=t^l(\widetilde Z_{B+l}-Z_{B+l}^{\rm mid})\). For a trial perturbation \(E_{ij}=w_{i+j}\), the row \((CE)_{i,\cdot}\) has Euclidean norm bounded by \(\sum_j |C_{ij}|\|w\|_2\) by the triangle inequality on the shifted subvectors. Thus
\[
 \|CE\|_F^2\le K\|w\|_2^2,\qquad K\le n\|C\|_F^2 .
\]
Singularity implies \(\|CE\|_F\ge1\) by a unit null vector. Applying the inflation inequality with \(1.03\) and \(35\), a proposed upper bound \(L\) on the price gives
\[
 \|CE\|_F^2\le K\left(1.03\,\frac{5L}{6\underline p_B}
                  +\frac{35a_0^2}{1-t^2}\right).
\]
Use \(L=(19/20)(6/5)\underline p_B/K\). Both the first-exit threshold and strict inequality with one are tested separately. The integer cofactor computation verifies the adjugate identity and recovers the original rational Frobenius norm exactly as an extra check.

**Upper trial.** Apply the Lagrange projectors already at \(B\) to the actual rational seeds, and generate each later trial ordinate directly by summing its modal powers. This avoids iterating the interval recurrence. The identity \(z=-1/(1+\sqrt{1-r})\) holds at the exact tie. Use the full second variation along the padded segment of each cell. At each switch the half-Hessian contribution is bounded by the interval upper endpoint of
\[
 \frac{\left((1-t)u_i+rtu_{i+1}\right)^2}{|K_t|}.
\]
The endpoint errors are independent interval enclosures. Squaring their full linear combination retains any certified cancellation. Multiply by the physical cell discount, sum, and include the same tail allowance as before. The resulting order-six upper prices are below \(1.48\cdot10^{-81}\) and \(3.42\cdot10^{-85}\), respectively.

This replay shares the orbit certificate, directed interval primitives and box tests with the original. The adjugate, structured matrix estimate, scalar Lipschitz test, alternate pole formula, modal construction and directional cell estimate provide independent checks of the main new steps. Run the code with Python using -B -S in the directory containing the original sources and data.

```python
from orders94 import *
from amplitude93 import sqrt
from math import prod
def det(A):
    A=[r[:] for r in A]
    p=1;sg=1
    for i in range(len(A)-1):
        if not A[i][i]:
            j=next((j for j in range(i+1,len(A)) if A[j][i]),None)
            if j is None:return 0
            A[i],A[j]=A[j],A[i];sg=-sg
        for row in A[i+1:]:
            for k in range(i+1,len(A)):
                row[k],rem=divmod(A[i][i]*row[k]-row[i]*A[i][k],p)
                need(not rem)
        p=A[i][i]
    return sg*A[-1][-1]

def certificate(Z,B,d):
    n=d+1; ix=range(n); T=S*1000**(2*d)
    M=[[Z[B+i+j].mid()*563**(i+j)*1000**(2*d-i-j) for j in ix] for i in ix]
    delta=det(M);need(delta!=0)
    adj=[[(-1)**(i+j)*det([[M[a][b] for b in ix if b!=i]
                 for a in ix if a!=j]) for j in ix] for i in ix]
    for i in ix:
        for j in ix:
            need(sum(adj[i][k]*M[k][j] for k in ix)==(i==j)*delta)
    scale=F(T,delta)**2
    V=scale*sum(x*x for row in adj for x in row)
    need(V==invnorm(Z,B,d))
    return scale*sum(sum(map(abs,row))**2 for row in adj)

def modal(m,X,Y,q,z,N,d):
    B=N-d; ts=[z**k for k in range(d)]
    # Apply the Lagrange basis to forward differences at B.
    amps=[]
    for j,t in enumerate(ts):
        seq=[x-q for x in Y[B:N]]
        for k,v in enumerate(ts):
            if j!=k:seq=[b-v*a for a,b in zip(seq,seq[1:])]
        amps.append(seq[0]/prod(t-v for k,v in enumerate(ts) if k!=j))
    lt(sum(mag(a) for a in amps), R(1,1000))
    H=Y[:N]+[q+sum(a*(t**(i-B)) for t,a in zip(ts,amps)) for i in range(N,185)]
    u=[a-b for a,b in zip(H,X)]
    for e in u:lt(mag(e),R(1,10**12))
    for h in H[1:]:within(h,R(5,100),R(13,100))
    value=R(0)
    for i in range(184):
        _,_,_,a,b=m.cell(X[i].pad(S//10**12) if i else R(0),
                          X[i+1].pad(S//10**12))
        for t,sign in ((a,-1),(b,1)):
            slope=sign*m.slope(t)
            pos(slope)
            value+=m.p[i]*mag((1-t)*u[i]+m.r*t*u[i+1])**2/slope
    return m.L*(value+4*m.p[184]/(1-m.r))

orbit()
row=json.loads(Path('proposals93.json').read_text())[0]
L=read(row['lambda']).pad(S//10**85)
m=Model(L);r=m.r
z=-1/(1+sqrt(1-r))
l=1/(2*(1+sqrt(r)))
q=m.c-m.c*expneg(L*l)/(1-l+r*l)
within(q,R(86,1000),R(87,1000));within(z,-R(55,100),-R(54,100))
Y=[R(0)]+[read(v) for v in row['ref'][:183]]+[q]
X=[R(0)]+[y.pad(S//10**48) for y in Y[1:]]
integer_bounds(m,X)
Z=[m.c-x for x in X]
for v in Z:need(v.h-v.l<=3*S//10**48)
for N in (24,25):
    p=[L*t for t in m.p]
    # Weighted determinant exclusion, accumulating repeated indices.
    eps=R(1,10**6)
    scalar=F(6,5)*F(p[N+1].l,S)*F(1,10**12)
    for B in range(N):
        defect=(Z[N]*Z[B+1]-Z[B]*Z[N+1])**2
        pos(defect)
        c={}
        for j,k in [(N,B+1),(B+1,N),(B,N+1),(N+1,B)]:
            if j:c[j]=c.get(j,R(0))+mag(Z[k])+eps
        norm=sum(c[j]**2/p[j] for j in c)
        scalar=min(scalar,F(6,5)*F(defect.l,norm.h))
    need(scalar>({24:F(34,10**28),25:F(32,10**29)}[N]))
    print('PASS scalar lower',N)
    last=scalar
    bounds={24:[F(121,10**14),F(367,10**11),F(812,10**10),F(164,10**6),F(97,1000)],
            25:[F(361,10**15),F(110,10**11),F(244,10**10),F(490,10**7),F(29,1000)]}
    for d in range(2,7):
        B=N-d
        U=modal(m,X,Y,q,z,N,d)
        K=certificate(Z,B,d)
        loB=F(p[B].l,S)
        lower=F(19,20)*F(6,5)*loB/K
        need(lower<F(p[N+d].l,S)*F(1,100*50000**2))
        need(K*(F(103,100)*lower*F(5,6)/loB+
                35*F(2,10**48)**2/(1-F(563,1000)**2))<1)
        if d==6:
            need(F(U.h,S)<{24:F(148,10**83),25:F(342,10**87)}[N])
        bound=bounds[N][d-2]
        need(F(U.h,S)<bound*last)
        print('PASS',N,d,'ratio below',bound)
        last=lower
```

## Theorem 55

The separate [critical-window derivation](Critical-review94.md) expands several compressed passages of the printed proof. The following checks include both parities and either sign of detuning.

* **Lines 1–31.** Let \(u=\widehat k\sigma\). From §§146–149, \(B\Gamma\delta^2=u/(e^u-1)+o(1)\). Since \(B\Delta=-\sigma\), \(Bd_B=u/(1-e^{-u})+o(1)\). Both main terms are uniformly bounded above and away from zero on every fixed compact real interval, including zero. Thus \(e=|\delta|\asymp B^{-1/2}\), \(d_B\asymp e^2\). The next site is bounded by §148, then each parity is bounded for every later index. Above onset the parity limit may be nonzero at finite \(B\), which does not affect this estimate. At \(h_c\), \(p_N=p_Br_c^2\) and \(\Gamma^2\delta^6 d_B^2\sim1/(\Gamma B^5)\). The quoted ratio to the *free scalar stride-two* price includes the division by \(4r_c/(1+r_c)^2\) from §174. Replacing \(r^B\) by \(r_c^B\) away from zero detuning would lose a factor \(e^{2\sigma}\).
* **Lines 33–44.** The signed hats near the mixed stationary pair are analytic because both switches are simple. Weight the variables \(1,2\) for \(x,\Delta\). A variation in \(P\) of weight \(k\ge2\) enters \(P\circ P\) at that weight as \((-1)^n-1\) times the monomial \(x^n\Delta^j\). Terms involving higher coefficients of \(P\) cost at least one additional weight. There are no pure parameter terms because the centered triple vanishes identically at zero for each parameter. The new divisor is \(a_c(1+r_c)\) for even \(n\) and \(a_c(1-r_c)\) for odd \(n\). Both are positive. The weighted cubic jet is the one in §148 by substituting its middle coordinate \(P(x)\) into the inverse-coordinate approximation. Its two-step cubic coefficient is \(-2(D+A^2)=-\Gamma\) in that section's notation. The derivative estimates refer to polynomials and do not require differentiating a true-orbit remainder.
* **Line 46.** Write \(u_i,v_i\) for the segment averages of \(g_2,g_3\) between the polynomial and actual triples at the shared first coordinate. Then
\[
 (u_i+v_i P'(\zeta_i))E_i + v_i E_{i+1}=O(e^6).
\]
All intervening arguments are \(O(e)\). The first coefficient tends uniformly to \(a_c>0\), the second to \(r_c a_c\). A common \(\theta<1\) bounds the backward factor for every sufficiently large budget. Consequently \(\sup_i|E_i|\le C e^6/(1-\theta)\), since the supremum was already finite by the crude \(O(e)\) bound. No rate of decay of the orbit at infinity is needed.
* **Lines 48–55.** The two-step increment has size \(O(e^3)\). In the difference of two such increments, the quadratic Taylor error is \(O(e)e^6=O(e^7)\) while the residual of the two-step map is \(O(e^6)\). The product \(S'_0 S_0\) has derivative \(O(e^4)\). Replacing its argument by \((-1)^i\delta\) costs \(O(e^6+ie^7)\), as the connecting segment stays in a fixed \(O(e)\) neighborhood for every index. The weighted degree-five term is odd and equals \((-1)^i ab\delta\). These estimates remain valid at large indices even when the coarse polynomial bound exceeds the actual error.
* **Lines 57–73.** The summed second-difference remainder is bounded by \(C e^6\sum_{k=0}^{j-2}(j-1-k)(1+k)=O((1+j)^3e^6)\). With \(q_p=y_{p+2}^*-y_p^*\) and \(d_p=(-1)^p ab\delta\), the constant and linear terms of the polygon on parity \(p\) are \(A-y_p^*+p q_p/2-d_p(p^2+2p)/8\) and \(-q_p/2+(p+1)d_p/4\). Their half-sums and half-differences give exactly the claimed \(C_\pm,D_\pm\). The \(i^2\) term is \(-d_p/8\). Prematurely replacing these constants and slopes by their leading approximations would lose the order-five control.
* **Lines 75–84.** The prescribed reference cancels both constants and leaves \(-i(-1)^i/2\) after division by the signed \(\delta d_B\). In the free reference the linear terms cancel exactly. The relative drift of the positive pole is \(O(e^4)\), and that of the negative one is \(-d_B/2+O(e^3)\). The second binomial gives coefficient \(D_-^2/C_-=-a^2\delta/4+O(e^6)\), preserving the sign of the amplitude. For any fixed \(M>1\) and large \(B\), the third derivative of a power gives the remainder \(O((1+i)^3M^ie^7)\), including the amplitude of order \(e\). Subtracting the true quadratic term gives
\[
 \frac{(-1)^i\delta}{8}\big(a(b-a)i^2+a^2 i\big),
\]
hence the printed \(1/4\) and \(\ell_B\), including the positive linear sign. Bounded detuning guarantees \(d_B/\delta^2=O(1)\).
* **Lines 86–97.** Local lower curvature from §176 bounds the errors at the four initial polygon coordinates by \(O(|q_B|)\) for a bounded scaled cost, since a remote point would already cost a fixed positive amount in cell units. The two-row Vandermonde determinant tends to \(-2\). The equations at indices 0 and 1 see coordinates through 3. Monicity gives \(\|P_0\|\le C(1+|q_B|\|P_0\|/e)\). The ratio tends to zero, so interpolation is stable. The limiting \(x^2-1\) forces distinct real roots and excludes a padded zero, including for competitors originally permitted lower degree or nonreal poles. The amplitudes then differ by \(O(|q_B|)\). On a fixed window, quadratic root-perturbation errors after scaling are \(O(|q_B|/e)\), as required. Use the finite-window lower limit first, discarding only nonnegative tangent remainders and the noise charge, then increase the window. The term \((1-r_c)g_0^2\) survives reflection and is exactly the boundary term needed for \(\|(I+s_*S^*)g\|^2\).
* **Lines 99–103.** Keep \(\Theta\) fixed when differentiating the kernel projection. Moving its zeros with the differentiation variable would give a spurious zero. At \(w=-s_*\) the first \(m-1\) derivatives vanish and \(\Theta^{(m)}(w)=m!(1-w^2)^{-m}b_{s_*}(w)^m\). The operator contributes the multiplier \(1-r_c\) before squaring. The kernel norm contributes \(1/(1-r_c)\) after squaring. The formula follows. An independent check without power series projection appears below.
* **Line 105.** Any bounded constant and linear directions are feasible. Subtract the bounded \(\ell_B\) before choosing the negative-root linear adjustment. The additional relative root perturbation is \(O(e^4)\) at the negative pole and \(O(e^5)\) at the positive one. Since \(d_B\ge c e^2\), positive-root dominance is uniform. For equal prescribed moduli the leading positive amplitude still dominates by a factor of order \(1/e\). The normalized trial may grow without bound at remote sites, so positivity there uses the tap formula of §248. The prefix box, right-only first-cell bound, reflection and tail majorant \(C(1+i)^6(\sup rM^2)^i\) justify summation. Physical roots lie inside the unit circle. The upper trial pays zero noise charge and the lower argument discards a nonnegative charge. Uniformity follows on arbitrary sequences of noise widths and compact detunings. Nothing here implies uniformity on an unbounded set of detunings.

## Independent elementary computation of the critical constants

Put \(s=s_*\), \(r=s^2\) and \(t=r^2\). The backward shift applied to polynomial times geometric sequences acts triangularly on each sign. Thus \(I+sS^*\) preserves and maps onto the space of polynomials of degree below \(m\) times \((\pm s)^i\), with nonzero diagonal entries \(1\pm r\). The highest coefficient on the negative sign becomes \(c_m(1-r)\). After factoring out \(s^i\), lower-degree polynomials on even and odd indices can be specified independently by taking half-sums and half-differences. The squared infimum divided by \(U\) reduces to
\[
 c_m^2(1-r)^2\,4^m(1+r)
 \min_{\deg P<m}\sum_{j\ge0}t^j\big(j^m-P(j)\big)^2 .
\]
For sufficiently small complex \(x,y\), take \(W_j(x)=(1-x/t)^j/(1-x)^{j+1}\). Summing the geometric series gives
\[
 \sum_{j\ge0}t^j W_j(x)W_j(y)=\frac1{(1-t)(1-xy/t)}.
\]
The coefficient of \(x^m\) in \(W_j(x)\) is a polynomial in \(j\) with leading coefficient \((1-1/t)^m/m!\), by expansion at zero. The last identity makes the coefficient polynomials orthogonal and gives squared norm \(t^{-m}/(1-t)\). Normalizing the leading coefficient to one proves that the displayed minimum is \((m!)^2 t^m/(1-t)^{2m+1}\). Substitution gives exactly the formula in §259 for \(m=1,2\). The algebraic projection identity also holds for general \(m\). Higher-order critical filters would still need a different proof of the attainable directions and of their unavoidable leading residual.
