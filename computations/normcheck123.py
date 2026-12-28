"""Audit Sections 669-671 and test moment and Euler claims.
Use python-flint 0.9.0 with assertions enabled. Input endpoint and physical
enclosures are accepted. This does not bound an infinite physical norm.
"""
from pathlib import Path
from math import comb, factorial, perm
from functools import lru_cache
from flint import arb as A, ctx
if not __debug__: raise RuntimeError("Run with assertions")
ctx.dps=100
pi=A.pi()
omega=2*pi*pi
R=A(202895118378028313)/10**18
C=A(485)/10000
# Coarser than the certified K,L values in endpoint111.log
K=A('241.72596317670','1e-11')
L=A('4503064022.213856','1e-7')
b=L-K
hh={}
for ln in Path('diag114-34.txt').read_text().splitlines():
    if ln.startswith('amplitudes '):
        _,k,l,r=ln.split()
        k=int(k)
        if not 1<=k<=10: continue
        for j in [0,1]:
            hh[j,k]=(-(-1)**k*A(l)-(-1)**j*A(r))*A(1,'1e-7')*omega**k/(pi*b)
            assert hh[j,k]>0
def amp(m,k):
    return hh[m%2,k] if k else (1 if m%2 else 1+2*K/b)
@lru_cache(None)
def geom(m):
    n=m+2
    return (omega/R)**(m+1)/(R*factorial(m)*b*n*A(n).sqrt())
@lru_cache(None)
def margin(m):
    return sum(amp(m,k)*A(1)/perm(m,k) for k in range(11))-C*geom(m)
def thresholds():
    assert geom(600)*C<A('.01') and omega/R<100
    for j,lo,hi,s in [(245,42081,42084,'24.6661'),(246,41832,41836,'24.2469')]:
        h=margin(j)
        assert A(s)<h<A(s)+A('.0001')
        # Integer powers avoid a comparison of two interval logarithms.
        def test(m,e):
            return (margin(m)/h)**10000*(A(m)/j)**e
        assert test(j+1,lo)<1<test(j+1,hi)
        assert all(margin(m)>1 and test(m,lo-110)>1 for m in range(j+2,600))
        assert A('.99')*(A(600)/j)**4>h
        print("PASS threshold",j,lo,hi,"over 10000 and gap > .011")
@lru_cache(None)
def moment(m):
    return A(1)/((m-10)*comb(m,10))
def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def projection():
    for E,Q,delta,fee in [('5e20','1.5e31','4','.86'),('1e21','1e31','1.12','.963'),('5e20','1.9e31','1.12','.982')]:
        peak=A(0)
        raw=A(0)
        def rad(m): return A(E)*(A(10)/11)**m
        for j in [239,240]:
            def cut(s,t): return A(Q)**2*moment(j)*moment(s+t-j)
            def mat(s,t): return cut(s,t)+(rad(s)**2 if s==t else 0)
            prev=[j,j+2,j+4]
            cols=[[mat(s,t) for s in prev] for t in prev]
            den=det(*cols)
            assert den>0
            for m in range(j+6,900,2):
                target=[cut(s,m) for s in prev]
                # Quantized Cramer proposals. Recompute the entire bound.
                lam=[]
                for k in range(3):
                    col=cols.copy()
                    col[k]=target
                    x=det(*col)/den
                    lam.append(A(round(float(x)*10**8))/10**8)
                v={s:-x for s,x in zip(prev,lam)}
                v[m]=1
                outer=sum((x*rad(s))**2 for s,x in v.items())
                inner=sum(cut(s,t)*x*y for s,x in v.items() for t,y in v.items())
                assert inner>0 and outer>0 and margin(m)>1
                ratio=((outer.sqrt()+inner.sqrt())/b+A(delta)*sum(map(abs,lam)))/margin(m)
                peak=peak.max(ratio)
                raw=raw.max((rad(m)+cut(m,m).sqrt())/(b*margin(m)))
            assert (rad(900)+cut(900,900).sqrt())/b<A('.1')
        assert peak<A(fee) and raw>1
        print("PASS projection",E,Q,delta,"maximum",peak.str(7),"raw",raw.str(7))
X={}
for ln in Path('allorders122.log').read_text().splitlines():
    if ln[:1].isdigit():
        n,s=ln.split(' ',1)
        m=int(n)-2
        if 227<=m<=244:
            X[m]=A(s.rsplit(' ',1)[0])*perm(227,2)/perm(m,2)
assert sorted(X)==list(range(227,245))
def squares():
    # Keep each unknown endpoint amplitude common across its whole parity.
    def forms(j,v):
        u=[sum(v[i]*v[k] for i in range(4) for k in range(4) if i+k==s) for s in range(7)]
        def mix(f): return sum(y*f(j+2*i) for i,y in enumerate(u))
        f=mix(X.get)-sum(amp(j,k)*mix(lambda m:A(1)/perm(m,k)) for k in range(11))
        return f,mix(geom)
    for j,lo,hi in [(227,'-.281','-.28'),(228,'-.104','-.103'),(229,'-.030','-.029'),(230,'-.00060','-.00058')]:
        f,g=forms(j,[14,-110,195,-100])
        h=f+C*g
        assert A(lo)<h<A(hi) and g<0
        print("PASS square",j,"value",h.str(8),"slope",g.str(7))
    for v,sgn,upper in [([10,-89,164,-86],1,'-.0164'),([10,-86,158,-83],-1,'-.0111')]:
        f,g=forms(227,v)
        h=f+A('.04829')*g
        assert h<A(upper) and sgn*g>0
        print("PASS pivot",v,"value",h.str(8),"slope",g.str(7))
def euler():
    for j,lo,hi in [(243,'.904','.905'),(244,'.857','.860')]:
        assert A(lo)<X[j]-margin(j)<A(hi)
    for m in range(245,801):
        q=A(perm(m-11,2))/perm(m-5,2)
        # Check both multipliers against the recurrence before using data.
        assert m*perm(m-2,3)*perm(m,2)==m*perm(m,5)
        assert m*perm(m-2,3)*perm(m-11,2)*perm(m-5,2)==m*perm(m-2,5)*perm(m-11,2)
        assert m*(1-q)>12 and q<((A(m)-2)/m)**6
    assert (A('.905')**2+A('.860')**2)*244/22<A('4.18')**2
    assert A('4.18')+A(2)*110/11<A('24.2469')
    print("PASS Euler seed and sufficient radius 110 conditional on physical norm")
if __name__=='__main__':
    thresholds()
    projection()
    squares()
    euler()
