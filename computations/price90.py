'''A critical risk enclosure from a feasible primal and its supporting plane.
Use python -B -S price90.py. Decimal constants in X are proposals only.
'''
from low88 import T, R, I, span, pos, lt, inside, check, maxabs
from orbitcoeff89 import lam, r, a, G, expm
C=(2-(1+r)/expm(lam*r/(1+r)))/lam**2
X=[R(i,10**14) for i in (
    0,5642431749587,1742906313614,5533970670414,2311160603251,
    5463730444346,2636766378437,5411244298270,2855828412233,
    5369323308906,3016297175018,5334489317055,3140352206645,5304763326447)]
for x in X[1:]:
    inside(x,0,C)

def J(t):
    return (t+(r-1)*t*t/2+(expm(lam*t)-1)/lam)/lam**2

def cell(x,y):
    def kernel(t):
        return (1-t)*x+r*t*y-(1+(r-1)*t-expm(lam*t))/lam**2
    probe=next(R(j,100) for j in range(1,100) if kernel(R(j,100)).b<0)
    def switch(end):
        p,n=end,probe
        pos(kernel(p))
        lt(kernel(n),0)
        for _ in range(44):
            t=(p+n)/2
            w=kernel(t)
            if w.a>0:p=t
            else:
                lt(w,0)
                n=t
        return I(min(p.a,n.a),max(p.b,n.b))
    u=R(0) if x.a==x.b==0 else switch(R(0))
    v=switch(R(1))
    lt(u,v)
    L=R(1,2)-(v-u)*(2-v-u)
    U=R(1,2)-(v*v-u*u)
    cost=x*L+r*y*U+2*(J(v)-J(u))-J(R(1))
    pos(cost)
    return cost,L,U

M=len(X)-1
cells=[cell(x,y) for x,y in zip(X,X[1:]+X[-1:])]
def total(values):
    return lam*(sum(r**i*y for i,y in enumerate(values[:-1]))+
                r**(len(values)-1)*values[-1]/(1-r))
cost=total([c[0] for c in cells])
gap=C*total([R(0)]+[maxabs(c[2]+d[1]) for c,d in zip(cells,cells[1:]+cells[-1:])])
risk=I((cost-gap).a,cost.b)
pos(risk)
price=a*(1-r)/2/risk
factor=4*r/(1+r)**2
odd=price*4/G/(1+r)**2
even=price/G/(1-r*r)**2
cross=even/(odd*factor)
second=4/(1+r*r)**2
lt(gap,R(1,10**14))
for label,value,lower in zip(('risk','price','factor','odd','even','cross','second'),
                 (risk,price,factor,odd,even,cross,second),
                 (65370509,196184232790,83186043,1524049799,398110183,3140173598,3996232325)):
    inside(value,R(lower,10**9),R(lower+1,10**9))
    print('PASS',lower,'< 10^9 *',label,'<',lower+1)

def threshold(h):
    s=expm(h)
    return (1-s*s)*(s*s+4*s-1)-h*s*(s*s+3)
pos(threshold(R(573739897,10**9)))
lt(threshold(R(573739898,10**9)),0)
print('PASS 1147479794 < 10^9 * threshold rate < 1147479796')
