"""Exact worst optimized debit on a parity box. Inputs are fractions or integers.
The program does not infer physical coefficient bounds. Provide those separately.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
assert __debug__
threshold=F(4095,8192)
def loss(a,b,r):
    assert all(type(x) in (F,int) for x in (a,b,r))
    assert 0<r<1 and min(a,b)>=0
    if b<=r*a:return F(0)
    if a<r*b:return b*b-a*a
    return F((b-r*a)**2,1-r*r)
def dual(a,b,r,t):
    assert 0<=t<=1
    return t*(b*b-r*r*a*a/(1-(1-r*r)*t))
def debit(box,ratios):
    """Box[0] is the predecessor interval. Return the sharp worst total."""
    assert len(box)==len(ratios)+1 and all(0<=a<=b for a,b in box)
    v=[F(0),F(0)]
    for i,r in enumerate(ratios,1):
        v=[max(v[j]+loss(x,y,r) for j,x in enumerate(box[i-1])) for y in box[i]]
    return max(v)
def parity(lo,hi,data):
    """data[k] encloses the normalized physical G[k]/c[k], including errors.
    For [lo,hi] inclusive require both initial predecessors, lo-2 and lo-1.
    Use 272,543 for the entire first block. Shorter prefixes do not certify it.
    """
    assert 272<=lo<=hi
    def deficit(k):
        a,b=data[k]
        assert type(a) in (int,F) and type(b) in (int,F) and a<=b
        return max(0,1-b),max(0,1-a)
    def calc(i):
        knots=range(i,hi+1,2)
        return debit([deficit(i-2)]+[deficit(k) for k in knots],[F(k-21,k+3) for k in knots])
    return tuple(calc(i) for i in [lo,lo+1])
if __name__=='__main__':
    h=F(1,2)
    t=debit([(0,0),(0,h),(h,h)],[h,h])
    assert t==F(1,3)<threshold<loss(0,h,h)+loss(0,h,h)==h
    print("PASS separate maxima",h,"joint",t,"threshold",threshold)
    count=0
    for j in [1,2,3,4,5,6,7,8,9]:
        r=F(j,10)
        assert debit([(0,0),(0,h),(h,h)],[r,r])==1/(2*(1+r))
        for a,b in product([F(z,10) for z in range(11)],repeat=2):
            p=0 if b<=r*a else (1 if a<r*b else (1-r*a/b)/(1-r*r))
            v=loss(a,b,r)
            assert dual(a,b,r,p)==v
            assert all(dual(a,b,r,F(i,10))<=v for i in range(11))
            count+=1
    print("PASS dual identity and exact maximizing slope in",count,"cases")
    rng=Random(133)
    for i in range(64):
        n=1+i%7
        ratios=[F(rng.randrange(1,100),100) for _ in range(n)]
        box=[sorted([F(rng.randrange(20),12),F(rng.randrange(20),12)]) for _ in range(n+1)]
        def all_cost(path):return sum(loss(a,b,r) for a,b,r in zip(path,path[1:],ratios))
        brute=max(all_cost(q) for q in product(*box))
        assert brute==debit(box,ratios)
        if n<=4:
            grid=[(a,(a+b)/2,b) for a,b in box]
            assert max(all_cost(q) for q in product(*grid))==brute
    print("PASS 64 exact endpoint enumerations plus interior samples through four steps")
    data={k:(1,2) for k in range(270,544)}
    assert parity(272,543,data)==(0,0)
    data[543]=(0,1)
    assert parity(272,543,data)==(0,1)
    data[542]=(F(1,2),2)
    assert parity(272,543,data)==(F(1,4),1)
    print("PASS synthetic length 272, last-slot failures and parity separation")

