'''Exact zero-rate amplitude enclosure and independent rational checks of the
fixed-stride stationary energy. Decimal Newton steps only propose rational
centres, then integer inequalities certify both corners. See Limits87.md.'''
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
from math import isqrt
def require(c,msg):
    if not c: raise ArithmeticError(msg)

def proposal(N,S):
    with localcontext() as ctx:
        ctx.prec=len(str(S))+25
        q=D(3)/32
        X=[D(0)]+[q]*N
        def cell(a,b):
            c=D(1)/2+a-b
            m=(4*c*c-8*a).sqrt()
            return 2*c*m, 2*m-8*c*(1-c)/m, -2*m-8*c*c/m
        for _ in range(10):
            b=[D(0)]*N
            d=[D(0)]*N
            for j in range(1,N):
                l,L,M=cell(X[j-1],X[j])
                r,R,P=cell(X[j+1],X[j])
                pivot=M+P-L*b[j-1]
                d[j]=(1-l-r-L*d[j-1])/pivot
                b[j]=R/pivot
            for j in reversed(range(1,N)):
                if j<N-1:d[j]-=b[j]*d[j+1]
                X[j]+=d[j]
        return [round(x*S) for x in X]

def certify(N=500, digits=245):
    S=10**digits
    X=proposal(N,S)
    rad=10**(digits-220)
    Q=3*S//32
    require(X[0]==0 and X[N]==Q,'endpoints')
    for x in X[1:]:require(rad<x<S//4-rad,'box')
    X += [Q,Q]
    def mass(a,b,up):
        c=S//2+a-b
        d=4*c*c-8*a*S
        require(d>0,'mixed')
        r=isqrt(d)
        return 2*c*(r+int(up))
    def point(j,sgn):
        return X[j]+(sgn*rad if j else 0)
    def slack(j,s):
        b=point(j,s)
        l=mass(point(j-1,-s),b,s>0)
        r=mass(point(j+1,-s),b,s>0)
        return s*(S*S-l-r)
    z=min(slack(j,s) for j in range(1,N+2) for s in (-1,1))
    require(z>0,'face')
    require(all(abs(x-Q)+rad < S//10**6 for x in X[230:]),'entry')
    require(z>3*S*rad,'scaled slack')
    return X,S,rad,Q


def amplitude():
    X,S,rad,Q=certify()
    J=230
    d=abs(X[J]-Q)
    require(d>rad,'orientation')
    lo=(d-rad)*3**J*(S-1200*(d+rad))
    hi=(d+rad)*3**J*(S+1200*(d+rad))
    base=71139769141532263077327462311669976125613118907351094557063309136366828214204306923127509852036453792930
    require(base*S*S < lo*10**105 <= hi*10**105 < (base+1)*S*S,'precision')
    print('PASS 1002 alternating faces, A_* times 10^105 strictly between',base,'and',base+1)

def minEnergy(s,mu,K,free):
    # Divide by U. Eliminate w_0,...,w_(K-1), optionally d, from the raw
    # periodic sum by Schur complements, keeping one final constant coordinate.
    xi=s*mu
    t=s**(2*K)
    n=K+int(free)+1
    H=[[F(0) for _ in range(n)] for i in range(n)]
    def add(a,b,c):
        for i,u in a.items():
            for j,v in b.items():H[i][j]+=c*u*v
    add({0:1,n-1:-1},{0:1,n-1:-1},1-xi*xi)
    g0=1/(1-t);g1=t/(1-t)**2;g2=t*(1+t)/(1-t)**3
    for i in range(K):
        row={i:xi}
        row[(i+1)%K]=row.get((i+1)%K,0)+s
        if free and i==K-1:row[K]=s
        scale=s**(2*i)
        add(row,row,scale*g0)
        if free:
            drift={K:s+xi}
            add(row,drift,scale*g1)
            add(drift,row,scale*g1)
            add(drift,drift,scale*g2)
    for i in range(n-1):
        require(H[i][i]>0,'pivot')
        for j in range(i+1,n):
            for k in range(i+1,n):
                H[j][k]-=H[j][i]*H[i][k]/H[i][i]
    return H[-1][-1]

def stationary():
    cases=0
    for s,mu in ((F(1,3),F(1,2)),(F(7,9),F(2,5)),(F(999,1000),F(1,3)),(F(1,16),F(17,18))):
        xi=mu*s
        def ratio(k):return (s**k-(-xi)**k)/(1-(-s*xi)**k)
        for k in (1,2,3,4,5,7,8,13,16):
            for free in (False,True):
                expected=(1-xi**2)*ratio(k)**2*(ratio(1)**2 if free else 1)
                require(minEnergy(s,mu,k,free)==expected,'stationary energy')
                cases+=1
    print('PASS',cases,'independent exact Schur complements, prescribed and free multipliers')
if __name__=='__main__':
    amplitude()
    stationary()
