"""Exact independent checks for the sharp examples in ClipDepth.md."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions")
def val(p,x):
    return sum(c*x**i for i,c in enumerate(p))
def integ(p,u,v):
    return sum(F(c,i+1)*(v**(i+1)-u**(i+1)) for i,c in enumerate(p))
def mul(p,q):
    v=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            v[i+j]+=x*y
    return v
def diff(p):
    return [i*x for i,x in enumerate(p)][1:]

previous=F(0)
for count,n in enumerate([*range(33,700),2**20,2**60],1):
    t=F(1,n)
    a=F(3,4)-t+t*t/2
    d=a*a-F(1,2)
    h,r=1-a,1-t
    C=(1-h*h)/2
    A=C/t
    B=(A-F(1,2))/(2-r)
    assert 0<previous<d<F(1,16) if count>1 else 0<d<F(1,16)
    previous=d
    K=mul([0,-r,1],[A+B,-B])
    W=[2-h*h/2,-2,F(1,2)]
    P=diff(diff(K))
    assert val(K,1)==val(W,1)==C and val(P,1)==1 and val(P,0)>1
    assert val(diff(K),0)<0 and val(diff(K),1)>0 and val(diff(W),2)==0
    assert val(K,r)==val(W,2-h)==0
    # Propagate from the left. Choose g'(0) by imposing g'(2)=0.
    pieces=[(F(0),r,-1,K),(r,F(1),1,K),(F(1),1+a,1,W),(1+a,F(2),-1,W)]
    y=F(0)
    v=-sum((u-l)*sign for l,u,sign,k in pieces)
    absK=pg=F(0)
    for l,u,sign,k in pieces:
        assert sign*val(k,(l+u)/2)>0
        f=[y-v*l+sign*l*l/2,v-sign*l,F(sign,2)]
        assert val(f,l)==y and val(diff(f),l)==v
        pg+=integ(mul(f,diff(diff(k))),l,u)
        absK+=sign*integ(k,l,u)
        y,v=val(f,u),val(diff(f),u)
        if u==1:assert y==0 and -F(1,2)<v<0
    assert (y,v)==(-d,0) and pg==absK>0
assert count==669
print("PASS",count,"rational clipping examples with positive density, nodes, slopes, jumps and cost identity")
