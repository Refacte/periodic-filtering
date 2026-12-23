"""Independent stress test of Theorem 35, with a larger guaranteed factor.
Uses the inherited integer arithmetic and adaptive upper solver.
Run python -B -S support90.py beside upper89.py and low88.py.
"""
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
import low88 as L
import upper89 as U

def check(cond):
    if not cond:
        raise ArithmeticError("failed comparison")

def threshold(n):
    if not 1 <= n <= 59:
        raise ValueError(n)
    return 440 if n == 1 else 266 if n <= 13 else 170 if n <= 30 else 143 if n <= 45 else 120

def part(i):
    old = U.target
    try:
        U.target = threshold
        return U.part(i)
    finally:
        U.target = old

def four(par):
    # Low rates, h=1, K=2. Use four constraints, step two.
    R, lt = L.R, L.lt
    _, r, s, l, v, _, P, Q, _ = par
    A = (1-l)**2/P + (1-v)**2/Q
    C = r*(l*l/P + v*v/Q)
    k = s*(l*(1-l)/P + v*(1-v)/Q)/(A+C)
    xi = 2*k/(1+(1-4*k*k).sqrt())
    w = L.span(xi-R(2,10000),xi+R(2,10000))
    t = w/s
    _, upper = L.compare(par,2)
    mult = L.span(R(99999,100000),R(100001,100000))
    c = R(4,5)*r*r
    row = [R(0)]*10
    for j in range(4):
        for i, x in enumerate([mult, -mult, R(-1), R(1)]):
            row[2*j+i] = row[2*j+i] + c**j*x
    contrast = sum(x*(-t)**i for i,x in enumerate(row))
    L.pos(contrast)
    rhs = [R(0)]*3 + [x/s**i for i,x in enumerate(row)] + [R(0)]*3
    # Reverse elimination. Indices 12 down to -3 relative to B.
    pivot = C/(A+C)
    pivots = [pivot]
    rhs0 = rhs[-1]
    L.pos(pivot)
    dual = rhs0**2/pivot
    for i in range(len(rhs)-2,-1,-1):
        rhs0 = rhs[i]-k*rhs0/pivot
        pivot = (A/(A+C) if i==0 else R(1))-k*k/pivot
        L.pos(pivot)
        pivots.append(pivot)
        dual = dual + rhs0**2/pivot
    # Independent tridiagonal check by leading determinants and the
    # explicit inverse formula. Leading[j] is the determinant on 0..j-1.
    diag = [A/(A+C)] + [R(1)]*14 + [C/(A+C)]
    check(len(rhs)==len(diag))
    def minors(diag):
        det = [R(1),diag[0]]
        for a in diag[1:]:
            det.append(a*det[-1]-k*k*det[-2])
            L.pos(det[-1])
        return det
    left = minors(diag)
    right = minors(diag[::-1])[::-1]
    check(left[-1].a <= right[0].b and right[0].a <= left[-1].b)
    for i,p in enumerate(reversed(pivots)):
        ratio = right[i]/right[i+1]
        check(p.a <= ratio.b and ratio.a <= p.b)
    cofactor = R(0)
    for i in range(3,13):
        for j in range(i,13):
            cofactor += (1 if i==j else 2)*rhs[i]*rhs[j]*left[i]*right[j+1]*(-k)**(j-i)
    audit = cofactor/left[-1]
    check(dual.a <= audit.b and audit.a <= dual.b)
    lower = R(994,1000)*contrast**2/dual
    lt(lower,1)
    lt(R(6,5)*upper*w*w,lower)
    lt(R(6,5)*upper*t**4,R(99,1000)*r)
    return lower

def finite():
    # N=2..60 uses the original lower row and the stronger upper row.
    for n in range(1,60):
        lower = 530 if n==1 else 320 if n<=13 else 205 if n<=30 else 172 if n<=45 else 145
        check(5*lower > 6*threshold(n))
        check(1000*F(675,1000)**n*F(75,925)*F(73,12) < threshold(n))
    # Audit the rational enclosure of the first denominator switch.
    t = 707106781186547524
    check(2*t*t < 10**36 < 2*(t+1)**2)
    print("PASS short comparisons, high rates and first switch bracket",flush=True)
    with ProcessPoolExecutor(5) as pool:
        boxes = list(pool.map(part,range(260)))
    print("PASS thresholds 440 266 170 143 120, rate boxes",sum(x for x,y in boxes),
          "suffix boxes",sum(y for x,y in boxes),flush=True)

def large():
    R = L.R
    for i in range(1400):
        four(L.params(L.span(R(i,2000),R(i+1,2000))))
    L.lt(R(20,100),four(L.params(R(1,5))))
    # Distant displacement, relaxed long strides, witness above the low band.
    check(F(96,1000)*F(6,10)**56 < F(1,10**9))
    check(F(994,1000)*F(16,100)*F(49,100)**12*F(1,10**12) > F(1,10**18))
    check(F(6,5)*F(9,10)*F(47,100)**48 < F(99,1000)*F(49,100)**37)
    b = F(997,3000)**2
    M = 10*F(1,5)*F(49,10)*F(65,1000)**2
    a = F(6,5)*F(6,100)
    check(F(1,5)*M > a*b)
    check(F(4,5) > b)
    check(F(99,1000)*M*F(4,5)**3 > a*b*b)
    check(F(99,1000)*M*F(4,5)**37*(F(4,5)/b)**24 > a)
    print("PASS 1400 low rate boxes, reverse elimination and absolute witness",flush=True)

if __name__ == "__main__":
    large()
    finite()
