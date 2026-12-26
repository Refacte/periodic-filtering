"""Cross-check of Theorem 91 and extension to 34/25 using the hat and hyperbolic coefficient system.
The proof of the scalar reductions and clipping test is in Fifth-review103.md.
Run from the package directory with python-flint 0.9.0. No optimizer is needed.
"""
from math import factorial
from itertools import product
from functools import lru_cache
from pathlib import Path
from ast import literal_eval
from jets97 import T, P, D, need, ctx
ctx.prec = 320
def base(l, r, den):
    alpha = T(P([D(l+r)/(8*den), D(r-l)/(8*den)]))
    unit = T(1)
    p, m = alpha.exp(), (-alpha).exp()
    c, b = (p+m)/2, (p-m)/2
    chi, S0, sp = b/c, b/alpha, (c-b/alpha)/alpha
    J = b*c/alpha
    decay = (-4*alpha).exp()
    s = (-2*alpha).exp()
    beta = ((1+decay)*(2*J-1)+8*s*J)/(2*J+1)
    z = -2/(beta+(beta*beta-4*decay).sqrt())
    need(-1 < z.value() < 0)
    a, t = [T(0)], [T(0)]
    C, B, S, E = [c], [b], [S0], [unit]
    R = [T(0)]
    power = unit
    for n in range(1,17):
        power = power*z
        Q = 2*(1+power)/(1-power)+chi
        k = 4/(1-decay*power)-2-chi
        g = S0-k*sp
        eta = (k*S0-sp)/g
        need(g>0)
        def derivative(U,V):
            return alpha*sum((i*U[i]*V[n-i] for i in range(1,n)),T(0))/n
        c0,b0,e0 = derivative(a,B),derivative(a,C),derivative(t,E)
        s0 = b0/alpha-sum((a[i]*S[n-i] for i in range(1,n)),T(0))
        tS = sum((t[i]*S[n-i] for i in range(1,n)),T(0))
        if n==1:
            an,tn = unit, Q
        else:
            forcing = c0-alpha*(k*s0+tS)+e0*(c-alpha*k*S0)
            forcing += sum(E[i]*(C[n-i]-alpha*(k*S[n-i]+R[n-i])) for i in range(1,n))
            G = forcing/(alpha*alpha*g)
            A = sum(a[i]*t[n-i] for i in range(1,n))
            need(Q*eta-1>0)
            an = (G+eta*A)/(Q*eta-1)
            tn = (Q*G+A)/(Q*eta-1)
        a.append(an);t.append(tn)
        C.append(c0+alpha*an*b)
        B.append(b0+alpha*an*c)
        E.append(e0+alpha*tn)
        S.append(s0+an*(c-S0))
        R.append(tS+tn*S0)
    av = [x.value() for x in a]
    bv = [D(0)]+[(t[i]/a[i]).value() for i in range(1,17)]
    return alpha.value(), z.value(), av, bv

raw = Path('lower102.py').read_text(encoding='utf-8')
weights = literal_eval(raw.split('weights=')[1].split('need(all(len(v)')[0].strip())
need(len(weights)==5 and all(len(row)==15 and min(row)>=0 for row in weights))
def classes(k):
    return (k,) if k<=4 else (5,6)
# Collect every placement by explicit ordered integer enumeration.
placements = {}
for p,q,j in product(range(1,18),repeat=3):
    if p+q+j<17: continue
    for P0,Q0,J0 in product(classes(p),classes(q),classes(j)):
        placements.setdefault((P0,Q0,J0),set()).add(min(17,p+q))
need(all(placements[x,y,j]==placements[y,x,j] for x,y,j in placements))
triples = sorted({tuple(sorted(v)) for v in placements})
need(len(triples)==36)

extra = [
 [925,1075,805,0,19,89,0,0,0,1032,0,0,0,43,0],
 [773,940,786,1263,0,521,0,0,543,0,193,0,117,0,0],
 [0,1106,0,0,0,102,0,0,90,0,0,0,0,0,0],
 [1264,794,1041,0,0,0,0,0,0,0,0,0,0,0,0],
 [0,1124,0,282,0,132,0,297,143,0,0,0,0,0,0]
]
def cell(l,r,den,extension=False):
    L,U,M = D(1)/2, D(49)/50, D(11)/4
    Emin,Emax = -D(16)/125, D(17)/50
    if extension:
        U,M,Emin = D(99)/100, D(47)/20, -D(15)/100
    cap = D(29)/10 if extension else M
    alpha,z,a,b = base(l,r,den)
    need(0<alpha<D(1)/2)
    need(all(x>0 for x in a[1:]))
    need(all(0<x<1 for x in b[1:]))
    need(all(L<x<U for x in b[5:]))
    squares = [D(0)]*2+[sum(a[i]*a[m-i] for i in range(1,m)) for m in range(2,17)]
    if extension:
        need(all(0<squares[m]<(D(51)/10 if m==2 else cap if m==4 else M)*a[m] for m in range(2,17)))
        # The lag-two and lag-four costs have independent absorbers.
        need((squares[2]-M*a[2])*cap/2 < M*a[1])
        need((squares[4]-M*a[4])*cap/2 < M*a[3]-squares[3])
        need(M*a[3]>squares[3])
    else:
        need(all(0<squares[m]<(5 if m==2 else M)*a[m] for m in range(2,17)))
    unit = D(0,1)
    lam = (-4*alpha).exp()
    co = (alpha.cosh(),alpha.sinh())
    # Positive series through degree 46, zero-based.
    S = [sum(alpha**n/(factorial(n)*(n+j+1)) for n in range(j%2,47,2))
         +D(0,2)/(2**47*factorial(47)) for j in range(15)]
    @lru_cache(None)
    def constants(m):
        x = z**m if m<17 else unit*abs(z).upper()**17
        # Write the Cauchy hats with one uncertain fraction in each.
        Q = 2+alpha.tanh()+4*x/(1-x)
        k = 4/(1-lam*x)-2-alpha.tanh()
        g = S[0]-k*S[1]
        eta = (k*S[0]-S[1])/g
        need(g>0 and k>0 and Q>U and Q*eta>1)
        return Q,k,g,eta
    @lru_cache(None)
    def coefficients(index,m):
        Q,k,g,eta = constants(index)
        return [alpha**(m-2)*(co[(m-i)%2]-(i+alpha*k)*S[m-i])/(factorial(m)*g)
                for i in range(m+1)]
    def kernel(index,xs):
        prod = P([1])
        for x in xs:
            prod *= P([1,x])
        return sum(prod[j]*v for j,v in enumerate(coefficients(index,len(xs))))
    Q,k,g,eta = constants(17)
    # Use the exact first majorant term including the extra factor alpha.
    ratio = 2*alpha*cap*17/256
    need(ratio<1)
    tail = unit*(alpha*cap)**12 * alpha*2**15*alpha.exp()*(16+alpha*k)/(g*factorial(15)*(1-ratio))
    lo = min(x.lower() for x in b[1:]+[L])
    hi = max(x.upper() for x in b[1:]+[U])
    for m in range(4,15):
        lower,upper = D(0),D(0)
        for i in range(m+1):
            val = kernel(17,[lo]*i+[hi]*(m-i))
            lower,upper = min(lower,val.lower()),max(upper,val.upper())
        tail += M**(m-3)*lower.union(upper)
    beta = b[:5]+[L,U]
    @lru_cache(None)
    def rem(m):
        _,_,_,e = constants(m)
        total = sum(a[i]*a[m-i]*kernel(m,[b[i],b[m-i]]) for i in range(1,m))
        at = sum(a[i]*a[m-i]*(b[i]+b[m-i])/2 for i in range(1,m))
        need(at>0)
        return (a[m]*(e*b[m]-1)-total)/at
    @lru_cache(None)
    def lift(i,j,m):
        if m<=3:return [(a[m]/squares[m],a[m]*b[m]/squares[m])]
        q,_,_,et = constants(m)
        x,y = beta[i],beta[j]
        w,d = (x+y)/2, kernel(m,[x,y])
        vals = []
        for e in ((Emin,Emax) if m==17 else (rem(m),)):
            A = (w*(et+e)+d)/(q*et-1)
            T0 = (w*(1+q*e)+q*d)/(q*et-1)
            vals.append((A,T0))
        return vals
    def rate(row):
        n = extra[row] if extension else weights[row]
        r = [None,0,*n[:3]]
        # exterior and inner classes are disjoint for total >= 17.
        cost = [L,U,Emin,Emax,M][row]
        sign = 1 if row%2==0 else -1
        fac = (Q-cost) if row<2 else D(1)
        a0,b0,c0 = coefficients(17,2)
        @lru_cache(None)
        def term(i,j,k0):
            ext = beta[k0]
            th,nu = n[k0+2],n[k0+8]
            vals = []
            for m in placements[i,j,k0]:
                w = (2000 if k0==1 else r[k0]) if k0<=4 else 2000-r[m] if m<=4 else 1000
                for H,T0 in lift(i,j,m):
                    t0 = (H*ext+T0)/2
                    poly = a0*H+2*b0*t0+c0*ext*T0
                    if row<2: rhs = fac*poly+(1-cost*eta)*t0
                    elif row<4: rhs = -cost*t0
                    else: rhs = poly+eta*t0-(Q*eta-1)*H/M
                    cor = th*(L*H-T0)+nu*(T0-U*H) if m==17 else D(0)
                    vals.append(((sign*w*rhs+cor)/1000).lower())
            return min(vals)
        vals = []
        for i,j,k0 in triples:
            a123 = (term(i,j,k0)+term(j,k0,i)+term(k0,i,j))/3
            cubic = kernel(17,[beta[i],beta[j],beta[k0]])
            vals.append((a123+sign*fac*(cubic+tail)).lower())
        return min(vals)
    return [rate(i) for i in range(5)]

if __name__ == '__main__':
    need(len(placements)==152 and len(triples)==36)
    print('PASS 152 ordered class placements and 36 unordered triples')
    # Arithmetic for the new interval, nearest endpoint alpha = 17/50.
    cap,early,m = D(29)/10, D(51)/10, D(47)/20
    need(early-cap<cap and m<cap<early)
    x = D(21)/10
    need((1+early)*D(17)/50<x)
    need(x*x/(6*(1-x*x/20)) < early*D(19)/100)
    need(2-3*D(19)/100-8*D(17)/150 > D(52)/100)
    need((2+early)*2*D(17)/150 < D(162)/100)
    need(len(extra)==5 and all(len(v)==15 and min(v)>=0 and max(v[:3])<=2000 for v in extra))
    print('PASS lag and determinant constants for 13/10 to 34/25')
    for l,r,extension in [(1164,1300,False),(1300,1360,True)]:
        values = [cell(p,p+1,1000,extension) for p in range(l,r)]
        minima = [min(column) for column in zip(*values)]
        need(len(minima)==5 and min(minima)>D(7)/10000)
        print('PASS', r-l, 'closed 0.001 cells from', l, 'to', r, 'in thousandths')
        print('Lower bounds by row', *(v.str(9) for v in minima))
