"""Blocked exact table, Theorem 59. Python 3.10+, python-flint.
This is a reference implementation. The small integer recurrence in ladder
is the default implementation for ordinary orders.
"""
from math import factorial
from flint import fmpz, fmpz_poly
from ladder import forcing, exact

def multiply(a,b):
    # Encode x as X and v as X^stride. No wrap or reduction.
    stride=1+max(i for i,j in a)+max(i for i,j in b)
    def encode(p):
        c=[0]*(stride*(1+max(j for i,j in p)))
        for (i,j),v in p.items():c[i+stride*j]=v
        return fmpz_poly(c)
    z=encode(a)*encode(b)
    return {(k%stride,k//stride):v for k,v in enumerate(z) if v}

def shift(c,half):
    # H(X+(v-1)/2,v) times 2^d, or H(X+1,v).
    d=max(i for i,j in c)
    fac=[fmpz(1)]
    for i in range(1,d+1):fac.append(i*fac[-1])
    a={(d-i,j):v*fac[i] for (i,j),v in c.items()}
    kernel={}
    for k in range(d+1):
        t=fac[d]//fac[k]
        if half:
            v=t<<(d-k)
            for j in range(k+1):
                kernel[k,j]=v if (k-j)%2==0 else -v
                v=v*(k-j)//(j+1)
        else:kernel[k,0]=t
    prod=multiply(a,kernel)
    return {(d-i,j):exact(v,fac[d]*fac[d-i]) for (i,j),v in prod.items() if i<=d}

def tile(q,a,h):
    # Input P has x^a v^b factored off. Output omits v^b and x^(a-t).
    t=min(a,2*h)
    d=max(i for i,j in q)
    w=shift(q,True)
    w=shift({(2*i,j):v<<(d-i) for (i,j),v in w.items()},False)
    power={}
    base=fmpz(1)
    for s in range(t+1):
        v=base<<(t-s)
        for j in range(s+1):
            power[t+s-2*j,j]=v
            v=v*(s-j)//(j+1)
        base=base*(a-s)//(s+1)
    return multiply(w,power),a-t,2*d+t

def table(m):
    if not __debug__:raise RuntimeError("enable assertions")
    if not isinstance(m,int) or m<7:raise ValueError("integer order >=7")
    den,src=forcing(m)
    B=fmpz(den[-1])*factorial(m)<<m
    factors=[exact(B,t) for t in den]
    data=[None]+[[a*factors[n] for a in src[n][:(n//2+1)]] for n in range(m)]
    rows=[None]*(m+1)
    def solve(l,r):
        if r-l==1:
            prev=0
            p=[]
            for j,t in enumerate(data[l]):
                prev=2*t-prev
                p.append(exact(prev,l-2*j))
            rows[l]=p
            return
        h=(r-l+1)//2
        mid=l+h
        solve(l,mid)
        for b in range(0,(mid+1)//2,h):
            a=max(0,l-2*(b+h-1))
            q={(n-2*j-a,j-b):rows[n][j] for n in range(l,mid)
               for j in range(b,min(b+h,len(rows[n]))) if rows[n][j]}
            if not q:continue
            block,offset,bits=tile(q,a,h)
            for (i,j),v in block.items():
                x,y=i+offset,j+b
                n=x+2*y-1
                if mid<=n<r and x>=2:
                    data[n][y]-=exact(v,1<<bits)
        solve(mid,r)
    solve(1,m+1)
    return tuple(den),tuple(tuple(int(exact((n-2*j)*v,factors[n-1])) for j,v in enumerate(rows[n]))
                            for n in range(1,m+1))

if __name__=='__main__':
    from ladder import table as reference
    from brisk import brisk,Q
    for m in (*range(7,19),23,32,43,64,73):
        assert table(m)==reference(m)
    for t in (Q(1),Q(2),Q(5,4)):
        for J,b in ((10000,48),(1000000,72)):
            assert brisk(t,J,b,method=table)==brisk(t,J,b)
    print('PASS blocked substitution 17 tables and 6 exact final outputs')

