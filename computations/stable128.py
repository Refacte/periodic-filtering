"""Exact checks for the nonamplifying angular test. The examples are abstract."""
from fractions import Fraction as Q
from math import comb
from itertools import combinations_with_replacement
if not __debug__:raise RuntimeError
def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(q):
                if y:r[i+j]+=x*y
    return r
def ev(p,x):
    r=Q(0)
    for c in reversed(p):r=r*x+c
    return r
def kernel(m):
    # sin(m arcsin y)/(my) by binomial expansion
    n=(m-1)//2
    p=[Q(0)]*m
    for j in range(n+1):
        for k in range(n-j+1):
            p[2*(k+j)]+=Q((-1)**(j+k)*comb(m,2*j+1)*comb(n-j,k),m)
    assert p[0]==1 and p[-1]!=0
    w=mul(p,p)
    w=mul(w,w)
    mass=2*sum(c/(j+1) for j,c in enumerate(w))
    assert mass>=Q(14,9*m)
    return [x/mass for x in w]
def setup(m,t,B):
    w=kernel(m)
    # In coordinate d=(x-t)/B, G/B is int_d^1 (y-d)w(y)dy.
    g=[sum(c/(j+2) for j,c in enumerate(w)),Q(-1,2)]
    g+=[c/((j+1)*(j+2)) for j,c in enumerate(w)]
    assert len(g)==4*m-1 and ev(g,1)==0 and ev(g,-1)==1
    eta=B*ev(g,(1-t)/B)
    xi=B*g[0]
    assert 0<=eta<=xi<=9*B/(14*m)
    return g,eta,xi
for m in (3,5,11,21,29,39,55):
    B=Q(9,2)
    t=Q(1,2)
    g,e,c=setup(m,t,B)
    gain=t-e-8*c
    print(m,'eta and xi upper in 1e-9, lower in 1e-6',-((-e*10**9)//1),-((-c*10**9)//1),(gain*10**6)//1)
    if m==55:assert gain>Q(1,4)
# An independent expansion into normalized angular moments.
def exacttest(m,A,t):
    B=1+A-t
    g,e,c=setup(m,t,B)
    p=[B*sum(g[k]*comb(k,j)*(-t)**(k-j)/B**k for k in range(j,len(g))) for j in range(len(g))]
    p[0]-=e
    assert ev(p,Q(1))==0
    q=[p[-1]]
    for k in range(len(p)-2,0,-1):q.append(q[-1]+p[k])
    q=q[::-1]
    assert mul(q,[-1,1])==p
    q2=mul(q,q)
    assert len(q2)==8*m-5
    grid=[Q(-2),Q(-1,3),Q(0),Q(1,2),Q(1),Q(5,3),Q(3)]
    H={x:B*ev(g,(x-t)/B)-e for x in grid}
    moment={x:[(x-1)**2*x**j for j in range(len(q2))] for x in grid}
    for x in grid:
        assert H[x]==ev(p,x) and e+H[x]>=max(t-x,0)
        for y in grid:assert abs(H[x]-H[y])<=abs(x-y)
    n=0
    for arr in combinations_with_replacement(grid,4):
        S=sum((x-1)**2 for x in arr)
        if S>A*A:continue
        E=sum(H[x]**2 for x in arr)
        assert E==sum(b*sum(moment[x][j] for x in arr) for j,b in enumerate(q2))
        v=min(*arr,Q(1))
        if v>=t:assert E<=c*c*S/(1-t)**2
        if v<t-e:assert E>=(t-e-v)**2
        n+=1
    return n
print('PASS exact moment reconstructions and sign bounds',sum(exacttest(m,Q(4),t) for m in (3,5,7) for t in [Q(-1),Q(0),Q(1,2)]))
