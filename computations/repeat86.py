'''Independent rational replay of all repeated regions. Imports only the two tables.
No floating proposals. Uniform kernel signs on dyadic probe intervals are
established from enclosures at the two weight extremes and strict convexity.
'''
from fractions import Fraction as F
from functools import lru_cache
from islands86 import GOOD,BAD

def must(h):
    if not h:raise ArithmeticError("inconclusive repeat certificate")

@lru_cache(None)
def e(x):
    # For x>=0, invert the positive exponential series and geometric remainder.
    must(0<=x<=10)
    v=t=F(1)
    for k in range(1,65):
        t=t*x/k
        v+=t
    y=t*x/(65-x)
    return 1/(v+y),1/v

e1=e(F(1)); e10=e(F(10)); e9=e(F(9))
must(e10[1]<F(1,22000) and 2-(1+e10[1])**2/(1-9*e10[1])>F(99948,100000))
def sign(x,y,w,t):
    def V(i):
        def component(b,r):
            return e(b*t)[i]-(1-x)*(1-t)-t*(1-y)*r[1-i]
        fast=component(10,e10);slow=component(1,e1)
        return [(1-u)*fast+u*slow for u in w]
    if max(V(1))<0:return -1
    if min(V(0))>0:return 1
    return 0
def aneg(x,y,w,inner):
    # Find a negative interior dyadic sample, then retain separated signed brackets.
    f=lambda t:sign(x,y,w,t)
    grid=[F(k,64) for k in range(1,64)]+[1-F(1,2**k) for k in range(7,40)]
    mid=next((t for t in grid if f(t)<0),None)
    if mid is None:
        # Compare exact enclosures of a single extreme to locate its minimum.
        def value(t):
            return (1-w[0])*(e(10*t)[0]-(1-y)*t*e10[0])+w[0]*(e(t)[0]-(1-y)*t*e1[0])-(1-t)*(1-x)
        g,h=F(0),F(1)
        for _ in range(32):
            p,q=(2*g+h)/3,(g+2*h)/3
            if value(p)<value(q):h=q
            else:g=p
        mid=(g+h)/2
        must(f(mid)<0)
    def root(p):
        u,v=p,mid
        for _ in range(34):
            q=(u+v)/2
            g=f(q)
            if g>0:u=q
            elif g<0:v=q
            else:
                for z in [(u+q)/2,(v+q)/2]:
                    g=f(z)
                    if g>0:u=z
                    if g<0:v=z
                if u==p:raise ArithmeticError("switch")
        return v if inner else u
    a=root(F(0)) if x>0 else 0
    b=root(F(1)) if y>0 else 1
    must(a<b)
    return (b-a)*(2-a-b), b**2-a**2

L=(F(0),F(1,10)); H=F('0.999286'),F('0.99948'); U=F(0),F('.22')
P=F(0),F(1,10**12); T=1-F(1,10**18),F(1)
margins=[]
def test(triple,v,w):
    x,y,z=triple
    for k in (0,1):
        left=aneg(x[k],y[1-k],v,k==1)[1]
        right=aneg(y[1-k],z[k],w,k==1)[0]
        margins.append((2*k-1)*(left+right-1))
for three,B in [((L,H,L),P),((H,L,H),P),((U,U,U),T)]:test(three,B,B)
for data,c in [(BAD,F(1,2)),(GOOD,F(1000))]:
    a,b=c*(1-F(1,10**8)),c*(1+F(1,10**8))
    def W(k):
        r=sorted([z**k for z in e9])
        return a/(a+r[1]),b/(b+r[0])
    rows=[tuple(F(int(s),10**14) for s in l.split()) for l in data.strip().splitlines()]
    start=6-len(rows)
    must(start in (-7,-3) and W(start-1)[1]<P[1] and W(5)[0]>T[0])
    must(0<rows[0][0] and rows[0][1]<L[1] and 0<rows[-1][0] and rows[-1][1]<U[1])
    for k,(l,h) in enumerate(rows,start):
        must(l<h and (h<0 if (data==BAD and k==1) else l>0))
    A=[H]+rows+[U]
    for i,k in enumerate(range(start,6)):test(A[i:i+3],W(k-1),W(k))
    if data==BAD:
        i=-start
        for d in [a,b]:
            val=(1-rows[i][0])*(1+d)-2*(e10[0]+d*e1[0])*(1-rows[i+1][1])+(e10[1]**2+d*e1[1]**2)*(1-rows[i+2][0])
            must(val< -F(77,1000)*(1+d))
must(len(margins)==50 and min(margins)>F(9,10**7))
print("PASS rational repeat, 50 faces, slack greater than 9e-7, tap bound, single-pole box")
