"""Arbitrary precision inversion of the normalized escape rate.

Run under Python 3.10+ with assertions. No external packages. The small J
branch calls inverse(..., 'plain'). The long branch works with two short
ends and a divided polynomial residual. See the general inversion supplement.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from inverse import _exp, inverse

def exact(a,b):
    q,r=divmod(a,b)
    assert r==0
    return q

@lru_cache(maxsize=1)
def table(m):
    """At weight n store (2n+4)! 2^(n+2) times the coefficients of P'."""
    assert m>=7
    fact=[1]
    for i in range(1,2*m+3):
        fact.append(fact[-1]*i)
    choose=[[1]]
    for i in range(1,m+2):
        old=choose[-1]
        choose.append([1]+[a+b for a,b in zip(old,old[1:])]+[1])
    # Scaled coefficients of u/log(1+u).
    alpha=[1]
    for n in range(1,m+2):
        alpha.append(sum((-1)**(r+1)*alpha[n-r]*exact(fact[2*n],(r+1)*fact[2*(n-r)])
                         for r in range(1,n+1)))
    den=[fact[2*n+4]<<(n+2) for n in range(m)]
    def forcing(i,j):
        n=i+2*j
        d=den[n-2]
        val=0
        for h in range(j+1):
            k=2*(j-h)
            # The even coefficient times the arctangent layer.
            val+=alpha[k]*choose[2*h+i][i]*exact(d>> (2*h+i), fact[2*k]*(2*h+1))
            # The odd coefficient times the logarithm layer.
            k+=1
            if h:
                val-=alpha[k]*choose[2*h+i-1][i]*exact(d>>(2*h+i), fact[2*k]*h)
            elif i:
                val-=2*alpha[k]*exact(d>>i,fact[2*k]*i)
        return val*(-1)**(j+i)
    rows=[]
    for n in range(m):
        row=[]
        prev=0
        for j in range((n+2)//2+1):
            prev=2*forcing(n+2-2*j,j)-prev
            row.append(prev)
        assert row.pop()==0
        # Solve the weight-n equation. Every shift raises the weight by k.
        for k in range(1,n//2+1):
            scale=exact(den[n],den[n-k]*(k+1)*(1<<k))
            binom=choose[k]
            for j in range((n-2*k)//2+1):
                c=rows[n-k][j]*choose[n-k-2*j][k]*scale
                for h,a in enumerate(binom):
                    row[j+h]-=c*a
        rows.append(tuple(row))
    return tuple(den),tuple(rows)

def coefficients(m,D):
    """P in scaled coordinates X=mx and V=m^2 v, coefficients rounded down."""
    den,rows=table(m)
    terms=[[0]*(m+1-2*j) for j in range((m+1)//2)]
    for n,row in enumerate(rows):
        f=den[n]*m**(n+1)
        for j,q in enumerate(row):
            i=n+1-2*j
            terms[j][i]=(q<<D)//(i*f)
    return terms

def polynomial(terms,X,V,D):
    y=0
    for row in reversed(terms):
        z=0
        for a in reversed(row):
            z=a+((X*z)>>D)
        y=z+((V*y)>>D)
    return y

def series(z,D,step):
    # atan(sqrt(z))/sqrt(z) or log(1+z)/z with the removable value 1.
    H=1<<D
    assert 0<=4*z<=H
    a=0
    for j in range(D-1,-1,-1):
        a=H//(1+step*j)-((z*a)>>D)
    return a

def logunit(a,b,D):
    assert 0<b<=a<=2*b
    H=1<<D
    z=((a-b)<<D)//(a+b)
    y=z*z>>D
    s=0
    for j in range(D-1,-1,-1):
        s=H//(2*j+1)+((y*s)>>D)
    return 2*z*s>>D

def logratio(a,b,D):
    n=0
    while a<b:
        a*=2
        n-=1
    while a>=2*b:
        b*=2
        n+=1
    assert abs(n)<=5
    return logunit(a,b,D)+n*logunit(2,1,D)

def circle(D):
    H=1<<D
    return 2*series(H//4,D,2)+4*series(H//9,D,2)//3

def update(L,J,D,m,terms,pi,seed,k):
    H=1<<D
    N=10*m
    V=(4*pi*pi*H)//(L*L)
    assert 0<=V*J*J<=41*H
    a=-H
    for _ in range(N):
        a+=(a*a+V*H)>>(D+1)
    y=seed
    for _ in range(k+2+N):
        assert y>H
        y=1+isqrt((2*y-H-V)*H-1)
    b=y-H
    assert 4*H<=5*N*min(-a,b) and N*max(-a,b)<=3*H
    # Divide the phase equation by C. Only a fixed number of final
    # operations involve fractions and each has O(D) bits.
    psi=Q(series(V,D,2),H)
    ell=Q(series(V,D,1),H)
    inv=psi+Q(V,H)*ell**2/(4*psi)
    gam=ell/(2*psi)
    def ang(x):
        return Q(2*series((V*H*H)//(x*x),D,2),x)
    def poly(x):
        return polynomial(terms,m*x,m*m*V,D)
    lg=Q(logratio(b*b+V*H,a*a+V*H,D),H)
    val=(J-2-2*N+Q(poly(b)-poly(a),H))*inv+ang(b)-ang(a)-gam*lg
    return max(J*H,min((J+3)*H,(val.numerator*H)//val.denominator))

def _reset(stats):
    if stats is not None:
        for key in ('branch','m','N','D','p','s','updates','steps'):
            stats.pop(key,None)

def bridge(t,J,b,stats=None):
    """Relative width at most 2**(-b). The optional dict receives work counts."""
    if not __debug__:raise RuntimeError('enable assertions')
    if not (isinstance(t,(int,Q)) and 1<=t<=2 and isinstance(J,int)
            and J>=20 and isinstance(b,int) and b>=1):
        raise ValueError('normalized rational t, integer J>=20, integer b>=1 required')
    _reset(stats)
    t=Q(t)
    n=J.bit_length()
    p=max(1,b+7-n)
    m=(p+13)//2
    N=10*m
    D=b+2*n+8*(b+n).bit_length()+70
    H=1<<D
    if stats is not None:stats.update(m=m,N=N,D=D,p=p)
    if J<32*N:
        if stats is not None:stats.update(branch='direct')
        a,c,e=inverse(t,J,b,'plain')
        assert e==0 and 0<a<=c<=a*(1+Q(1,1<<b))
        return a,c
    pi=circle(D)
    def window(l,u):
        return Q(2*(pi-32),u)**2,Q(2*(pi+32),l)**2
    lo,hi=window(J*H,(J+3)*H)
    if hi<=lo*(1+Q(1,1<<b)):
        if stats is not None:stats.update(branch='elementary')
        return lo,hi
    k=(D-1).bit_length()
    seed=int(2*H*_exp(t*(1<<k),D))
    terms=coefficients(m,D)
    # 2^(-s) bounds the Lipschitz constant of the divided phase update.
    s=(J**3//(2048*N**3+256*J)).bit_length()-1
    assert s>=3
    repeats=(p+4+s-1)//s
    L=J*H
    for _ in range(repeats):
        L=update(L,J,D,m,terms,pi,seed,k)
    r=1<<(D-p)
    a,c=window(max(J*H,L-r),min((J+3)*H,L+r))
    if stats is not None:stats.update(branch='bridge',s=s,updates=repeats,steps=repeats*(2*N+k+2))
    assert 0<a<=c<=a*(1+Q(1,1<<b))
    return a,c

def order(t,J,k):
    """Return a certified relative width at most J^(-2k-3)."""
    if not (isinstance(k,int) and k>=0 and isinstance(J,int) and J>=20):
        raise ValueError('nonnegative integer k and integer J>=20 required')
    return bridge(t,J,(2*k+3)*J.bit_length())

def compressed(R,N,b,stats=None):
    """Inverse of R*2^(-N), returning (lo,hi,e) in the notation of Theorem 30."""
    if not __debug__:raise RuntimeError('enable assertions')
    if not (isinstance(R,(int,Q)) and R>0 and isinstance(N,int) and N>=0
            and isinstance(b,int) and b>=1):
        raise ValueError('positive rational R, integer N>=0 and integer b>=1 required')
    from phasefast import _normalize
    t,J=_normalize(Q(R),N)
    if J<20:
        _reset(stats)
        if stats is not None:stats.update(branch='short')
        return inverse(R,N,b,'plain')
    lo,hi=bridge(t,J,b,stats)
    return lo,hi,0

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    from phasepoly import P
    from phasefast import _pi
    from ninth import ninth
    den,rows=table(34)
    for n,row in enumerate(rows):
        for j,q in enumerate(row):
            i=n+1-2*j
            assert Q(q,den[n]*i)==P(i,j)
    for d in (80,128,256,512,1024):
        pi=circle(d)
        lo,hi=_pi(d+12)
        assert Q(pi-32,1<<d)<lo<=hi<Q(pi+32,1<<d)
    def compare(a,c,l,u,b):
        assert 0<a<=c and c<=a*(1+Q(1,1<<b)) and max(a,l)<=min(c,u)
    reused={'tag':'keep'}
    bridge(1,10000,40,reused)
    assert reused['updates']==8
    bridge(1,20,1,reused)
    assert reused['branch']=='direct' and 'updates' not in reused and 's' not in reused
    compressed(1,0,1,reused)
    assert reused=={'branch':'short','tag':'keep'}
    bins={}
    tests=[(20,1),(100,56),(10000,6),(10000,40),(10000,54),
           (32*300-1,54),(32*300,54),(32*300+1,54),(20000,80)]
    for t in [Q(1),Q(2),1+Q(1,1<<110),Q(4,3),2-Q(1,1<<110)]:
        for j,b in tests:
            stat={}
            a,c=bridge(t,j,b,stat)
            name=stat['branch']
            bins[name]=bins.get(name,0)+1
            l,u,e=inverse(t,j,b+14,'plain')
            assert e==0
            compare(a,c,l,u,b)
            if name=='bridge':assert a<=l<=u<=c
    assert bins==dict(direct=15,elementary=5,bridge=25)
    for j in (10**4,10**6,10**12,10**20):
        l,u=ninth(Q(1),j)
        a,c=order(1,j,3)
        assert (c-a)*j**9<=a and max(a,l)<=min(c,u)
    for R,N,b in [(Q(1,7),10,24),(Q(1,1<<70),12,50),(Q(129,4),10,35),
                  (Q(1024),0,47),(Q(7,5),10**80,104),(Q(1<<61),10061,64)]:
        a,c,e=compressed(R,N,b)
        l,u,f=inverse(R,N,b+6,'auto' if N>100000 else 'plain')
        assert abs(e-f)<=2
        compare(a,c,l*Q(2)**(f-e),u*Q(2)**(f-e),b)
    for j,k in [(10**4,4),(10**6,4),(10**12,2)]:
        stat={}
        b=(2*k+3)*j.bit_length()
        a,c=bridge(Q(4,3),j,b,stat)
        assert (c-a)*j**(2*k+3)<=a
        print(j,k,stat,'relative width',float(c/a-1))
    print('PASS 306 exact coefficients, 45 direct inverse checks',bins,
          'four ninth-order tests and six compressed input checks')

