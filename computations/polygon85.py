'''Independent route to the compressed filter through a rational polygon.
Closed-form nodal geometric tails, both affine moments, and exact transfer.
'''
from fractions import Fraction as F
from assembled84 import checked,evaluate,parse,read_bank,Box,box,bits,swift,check
from functools import lru_cache

def rationalize(record):
    k=record['k'];M=5*k+2
    H=[[parse(y) for y in a] for a in record['heights']]
    bank=read_bank(record['bank'])
    D=parse(record['D']);check(D>=0)
    check(len(H)==1+len(bank) and len(H[0])==5*k+1 and all(len(h)==k+2 for h in H[1:]))
    check(all(h[0]==h[-1]==0 for h in H))
    p=158+bits(1+D)+bits(1+1/min(l for c,l in bank)**4)
    T=1<<p
    @lru_cache(None)
    def exp(t):
        return Box(1) if t==0 else swift(box(t),p+36)
    def snap(a):return F(round((a.l+a.r)*T/2),T)
    def diff(a,b):return max(abs(a.l-b),abs(a.r-b))
    moment=sum(c/l for c,l in bank)
    # Work directly with future-tap polygons. Horner accumulation implements
    # the shifted supports, independently of the explicit sum in compressed85.
    A=[Box(-z) for z in H[0]]+[Box(0)]
    check(len(A)==M)
    last=[];loss=F()
    for (c,l),q in zip(bank,H[1:]):
        r=exp(l);g=Box(0)
        for j in range(M+1):
            g=g*r
            if 4*k<=j<=5*k+1:g+=q[j-4*k]
            base=c*(exp(l*j)/l-g)
            if j<M:A[j]+=base
        y=snap(base);u=snap(r)
        check(0<=u<1 and r.r<1)
        last.append((y,u))
        loss+=diff(base,y)/(1-r.r)+abs(y)*diff(r,u)/((1-r.r)*(1-u))
    z=[moment]+list(map(snap,A[1:]))
    loss+=sum(diff(a,b) for a,b in zip(A,z))
    z.extend(sum(y*r**j for y,r in last) for j in (0,1))
    now=[1+z[1]-z[0]]+[z[j-1]-2*z[j]+z[j+1] for j in range(1,M+1)]
    tail=[(r,[y*(1-r)**2]) for y,r in last]
    checked([0],bank,now,tail)
    return now,tail,(1+2*D)*loss,p

def direct(record,depth=16,tol=F(1,10**11)):
    now,tail,err,p=rationalize(record)
    y,w,calls=evaluate([0],record['D'],record['bank'],now,tail,p+12,depth,tol)
    return y,err,calls
