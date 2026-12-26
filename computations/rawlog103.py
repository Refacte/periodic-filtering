"""Short recurrence for the logarithmic coefficients of log radius.
See Orders103.md. All series in this file are in epsilon."""
from flint import arb_series as S, arb as B, ctx
from pathlib import Path
def check(p,*msg):
    if not p:raise ArithmeticError(msg)
def raw(N):
    ns={}
    src=Path("drift99.py").read_text().split("print('PASS critical")[0]
    check(src.count("prec=290")==src.count("range(110)")==1)
    exec(src.replace('prec=290','prec=2048').replace('range(110)','range(1500)'),ns)
    cap=2*N+4
    ctx.cap=cap
    one=S([1]); zero=S([]); ep=S([0,1])
    z=-(one-ep).sqrt()
    def data(a):
        e=a.exp()
        return (e**(-4),(e-1/e)/(e+1/e),(e+1/e)/2,(e-1/e)/2)
    def rows(a,x):
        r,c,g,b=data(a)
        d=a*g-b
        return (2+c+x*(2-c),x-1,
         (1-r*x)*(a*b+(2+c)*d)-4*d,
         (1-r*x)*(a*g+(2+c)*a*b-b)-4*a*b)
    def det(a,x):
        p,q,u,v=rows(a,x)
        return p*v-q*u
    alpha=S([ns['a']])
    jac=det(alpha+ep,S([-1]))[1]
    check(abs(jac)>0)
    for i in range(1,cap):
        r=det(alpha,z)
        check(r.prec>=cap)
        alpha-=ep**i*(r[i]/jac)
    val=det(alpha,z)
    check(val.prec>=cap and all(val[k].contains(0) for k in range(cap)))
    r,c,g,b=data(alpha)
    p,q,u,v=rows(alpha,z)
    A=[zero,-q/p];T=[zero,one]
    E=[[(sign*alpha).exp()] for sign in (1,-1)]
    F=[b]
    def rem(n,a,t):
        def factor(i):
            return ep if n%2 or i%2==0 else one
        pair=[]
        for sign,L in zip((1,-1),E):
            pair.append(alpha*((t+sign*a)*L[0]+
                sum((i*(T[i]+sign*A[i])*L[n-i]*factor(i) for i in range(1,n)),zero)/n))
        f=(pair[0]-pair[1])/2-a*b-sum((A[i]*F[n-i]*factor(i) for i in range(1,n)),zero)
        return pair,f
    def store(n):
        pair,f=rem(n,A[n],T[n])
        for L,v in zip(E,pair):L.append(v)
        F.append(f)
    store(1)
    def strip(s):
        check(s[0].contains(0) and s.prec>=N+2)
        return S([s[k] for k in range(1,s.prec)],prec=s.prec-1)
    for n in range(2,2*N+4):
        x=z**n
        p,q,u,v=rows(alpha,x)
        D=p*v-q*u
        pair,f=rem(n,zero,zero)
        def conv(X):
            return sum((A[i]*X[n-i]*(ep if n%2 or i%2==0 else one) for i in range(1,n)),zero)
        # t*b in the second row, independent of a*t in the first
        tb=sum((T[i]*F[n-i]*(ep if n%2 or i%2==0 else one) for i in range(1,n)),zero)
        d=q*conv(T)
        e=(1-r*x)*((pair[0]+pair[1])/2+(2+c)*f-tb)-4*f
        if n%2: D,d,e=map(strip,(D,d,e))
        check(abs(D[0])>0)
        A.append((q*e-v*d)/D)
        T.append((u*d-p*e)/D)
        check(min(T[n].prec,A[n].prec)>=N+1,n)
        store(n)
    check(T[3][0]>0)
    return [T[2*k+1]/T[3]**k for k in range(N+2)]
def test(j,beta,series):
    v=S([])
    for k in range(j+1):
        q=series[k]
        for s in range(j-k):
            q=q*(-(2*k+1)-s/beta)/(s+1)
        v+=q
    return v
def solve(N,J):
    R=raw(N)
    ctx.cap=N+1
    e=S([0,1])
    u=S([B(1)/2])
    for n in range(1,N+1):
        j=n+1 if J==0 else J
        y=test(j,u,R)
        check(y.prec>=N+1 and all(y[k].contains(0) for k in range(n)))
        pivot=B((-1)**(j+1)*2**j)/(j*(j-1))
        u-=e**n*(y[n]/pivot)
        rr=test(j,u,R)
        check(rr.prec>=N+1 and rr[n].contains(0))
    return [-u[n] for n in range(1,N+1)]

if __name__=='__main__':
    n=24
    a=solve(n,0)
    b=solve(n,n+1)
    print('PASS two extraction schemes through order',n,'using odd degrees through',2*n+3)
    for j,(u,v) in enumerate(zip(a,b),1):
        check(u.overlaps(v) and u.rad()<B('1e-80') and v.rad()<B('1e-80'))
        check((-1)**j*u>0 and (-1)**j*v>0)
        print('PASS',j,u.str(34))
    check(B('-2.501673')<a[2]<B('-2.501672'))
