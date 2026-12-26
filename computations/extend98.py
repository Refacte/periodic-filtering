"""A cone for the switch coordinates on 1/10 <= lambda <= 1/4.
Run with Python 3.12 and python-flint 0.9.0 alongside jets97.py.
The arithmetic of its Taylor models is used for the initial coefficients only.
"""
from math import factorial
from itertools import product
from jets97 import D, P, T, ball, need

L, U = D(485)/1000, D(974)/1000
M = D(33)/10
N = 12

def initial(rate):
    # Unscaled chord recurrence with X_1 = -rate^2.
    r, s = (-rate).exp(), (-rate/2).exp()
    a = (1-r)/rate
    b = (1-a)/rate
    beta = ((1+r+4*s)*a-s*(1+r)/2)/(a+s/2)
    z = -2/(beta+(beta*beta-4*r).sqrt())
    u = 1/(2+2*s)
    v = u+D(1)/2
    ku, kv = u*a-b, v*a-b
    base = 2*(v*(1-v)/kv-u*(1-u)/ku)
    need(ku<0 and kv>0 and base>0 and z<0 and z>-1)
    y = [T(0), T(1)]
    us, vs = [u], [v]
    eu, ev = [1-u+r*u], [1-v+r*v]
    zp = [T(1)]
    for i in range(N+1):
        zp.append(zp[-1]*z)
    for n in range(1,N+1):
        def one(ts,es,k):
            h = -sum((i*ts[i]*es[n-i] for i in range(1,n)), T(0))/n
            p = -(h+sum(ts[i]*(1-r*zp[n-i])*y[n-i] for i in range(1,n)))/k
            return h,p,(1-ts[0]+r*ts[0]*zp[n])/k
        h,pu,ru = one(us,eu,ku)
        f,pv,rv = one(vs,ev,kv)
        if n>1:
            d = sum(vs[i]*vs[n-i]-us[i]*us[n-i] for i in range(1,n))
            top = (1-zp[n])*(2*v*pv-2*u*pu+d)+2*zp[n]*(pv-pu)
            y.append(-top/(base*(1-zp[n-1])*(1-r*zp[n+1])))
        us.append(pu+ru*y[n])
        vs.append(pv+rv*y[n])
        eu.append(rate*h-eu[0]*us[n])
        ev.append(rate*f-ev[0]*vs[n])
    w = 2*(vs[1]-us[1])
    need(w>0)
    aa, bb = [D(0)], [D(0)]
    scale = T(1)
    for n in range(1,N+1):
        scale = scale*w
        aa.append((2*(vs[n]-us[n])/scale).value())
        bb.append((-(vs[n]+us[n])/(vs[n]-us[n])).value())
        need(aa[n]>0 and bb[n]>0)
        if n>=3:
            need(bb[n]>L and bb[n]<U)
    aa[1] = D(1)
    return z.value(), aa, bb

def cell(left, right, unit):
    rate = T(P([D(left+right)/(2*unit),D(right-left)/(2*unit)]))
    z, a, b = initial(rate)
    alpha = rate.value()/4
    need(alpha>0 and alpha<D(1)/10)
    chi = alpha.tanh()
    r = (-4*alpha).exp()
    mu = abs(z).upper()
    def Q(i):
        x = ball*mu**i
        return 2+chi+4*x/(1-x)
    q = Q(N+1)
    q0 = Q(5)
    qt = Q(N)
    for i in range(2,N+1):
        need(sum(a[j]*a[i-j] for j in range(1,i))<M*a[i])
    need(b[1]>L and b[1]<1 and b[2]<L)
    high = b[1].union(U).upper()
    low = b[2].lower()
    need(high<1 and low>0)
    weight = a[2]*(qt.upper()-L)/(b[1]+L)
    need(weight>0 and b[1]-L>weight*(L-b[2]))
    need((q-L)/L<M and q>U)
    x = ball*mu**(N+1)
    k = 2-chi+4*r*x/(1-r*x)
    s = [sum(alpha**h/(factorial(h)*(h+j+1)) for h in range(j%2,30,2))
         + ball*D(2)/(10**30*factorial(30)) for j in range(7)]
    g = s[0]-k*s[1]
    eta = (k*s[0]-s[1])/g
    need(g>0 and k>0 and q*eta>1)
    def d(m,xs):
        # Symmetrize over m arguments. The coefficient of t^j receives e_j/binom(m,j).
        e = [D(1)]+[D(0)]*m
        for arg in xs:
            for j in range(m,0,-1):
                e[j] += arg*e[j-1]
        val = sum(e[j]*((alpha.cosh() if (m-j)%2==0 else alpha.sinh())
                       -(j+alpha*k)*s[m-j]) for j in range(m+1))
        return val*alpha**(m-2)/(factorial(m)*g)
    def hull(vals):
        vals = list(vals)
        return min(v.lower() for v in vals).union(max(v.upper() for v in vals))
    ends = [L,U]
    rest = [low,high]
    error = D(0)
    for m in range(4,7):
        rng = hull(d(m,[u]+[low]*i+[high]*(m-1-i))
                   for u in ends for i in range(m))
        error += rng.union(D(0))*M**(m-2)/L
    # Every later term has ratio <= 2*alpha*M*9/(8*8).
    rho = 2*alpha*M*9/64
    need(rho<1)
    error += ball*(alpha*M)**5*128*alpha.exp()*(8+alpha*k)/(g*L*factorial(7)*(1-rho))
    def cubic(i,x,y):
        if i<=4:
            return sum((a[p]*a[i-p]*d(3,[b[p],b[i-p],y]) for p in range(1,i)), D(0))/a[i]
        return (q0-x)*hull(2*d(3,[u,v,y])/(u+v) for u,v in product(ends,rest))
    def margin(i,x,y,B):
        force = d(2,[x,y])+(cubic(i,x,y)+cubic(5,y,x))/2
        w = (x+y)/2
        return (q-B)*(force+error*w)+(1-B*eta)*w
    margins = []
    for B,sgn in [(L,1),(U,-1)]:
        for y in ends:
            one = margin(1,b[1],y,B)
            margins.append(sgn*one)
            for v in ends:
                margins.append(sgn*(one+weight*margin(2,b[2],v,B)))
            for i in [3,4]:
                margins.append(sgn*margin(i,b[i],y,B))
            for v in ends:
                margins.append(sgn*margin(5,v,y,B))
    return min(t.lower() for t in margins)

if __name__ == '__main__':
    unit = 200
    cuts = list(range(unit//10,unit//4+1))
    need(10*cuts[0]==unit and 4*cuts[-1]==unit)
    bounds = []
    for x,y in zip(cuts,cuts[1:]):
        need(x<y)
        m = cell(x,y,unit)
        if not m>D(3)/1000:
            raise ArithmeticError(x,y,m)
        bounds.append(m)
    print('PASS',len(bounds),'closed parameter cells on [1/10,1/4]')
    print('PASS base through',N,'and all higher degrees, minimum tested margin',min(bounds))
