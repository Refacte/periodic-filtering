"""Validated one-sided grid tests. Run in the edition root with assertions.
Inputs must contain the exact function values. All conditional tests assume
the eleven endpoint enclosures. No stationary-time samples are asserted.
"""
from flint import arb as B, acb as Z, ctx
import json, hashlib
from pathlib import Path
from math import prod
import grid115
if not __debug__: raise RuntimeError("Enable assertions")
D=226*227
N=2048
def inputs(samples,radius,derivative):
    n=len(samples)
    r,d=B(radius),B(derivative)
    s=[Z(v) for v in samples]
    if not(n>225 and r.is_finite() and d.is_finite() and 0<r<1 and d>=0
           and all(v.is_finite() for v in s)): raise ValueError('invalid grid')
    return s,r,d.upper()
def upper(samples,radius,derivative):
    s,r,d=inputs(samples,radius,derivative)
    e,u=grid115.upper(s,r,d)
    if not(e.is_finite() and u.is_finite()):raise ArithmeticError('increase precision')
    return e.upper(),u.upper()
def known(path,sha):
    raw=Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=sha:
        raise ValueError("changed coefficient or grid file")
    return raw.decode('utf8')
def margins():
    # Generate v_n, s_n and the unperturbed U_n/b.
    p=B.pi()
    A=2*p*p
    R=B('.202895118378028313')
    b=B('4503063780.4878928094','1e-8')
    K=B('241.725963176696733517','1e-12')
    data=[s.split()[1:] for s in known('diag114-34.txt','a881f6359e50827c2ad92d09a247e586ec099ef65acb74f00055f96e1934a0d4').splitlines() if s.startswith('amplitudes ')]
    assert [int(row[0]) for row in data]==list(range(34))
    h=[[A**j*(-(-1)**j*B(l)-(-1)**i*B(r))*B(1,'1e-7')/(p*b)
        for j,(_,l,r) in enumerate(data[:11])] for i in (0,1)]
    assert all(x>0 for row in h for x in row[1:])
    from math import factorial
    g=B('.0485')*A**228/(b*R**229*factorial(227))
    for a in range(225,2301):
        n,m=a+4,a+2
        u=1+(1-n%2)*2*K/b+sum(h[n%2][j]/prod(range(m+1-j,m+1)) for j in range(1,11))
        v=u-g/(n*B(n).sqrt())
        assert v<0 if a==225 else v>1
        yield a,v,B(m*(m-1))/D,u
        g*=A/(R*(m+1))
def tuned():
    return [Z(B(x),B(y)) for x,y in json.loads(known('gauge116-samples.json','2f4fa2cede91b840270a5f48b9a244e438744956e7cdbf86af32694045d51090'))['tuned']]
def certify(samples,derivative,stationary=False):
    """N=2048, r^N=.041. Supply enclosures for full f (or S with
    arbitrary low polynomial if stationary=True) and a derivative norm
    bound from degree 2048 onward for the corresponding series. Only True proves signs."""
    q=B(41)/1000
    s,r,d=inputs(samples,q.root(N),derivative)
    if len(s)!=N or not d<=224381: return False
    if stationary:s=[v+g for v,g in zip(s,tuned())]
    obs=Z.dft(s)
    if not all(v.is_finite() and v.imag.contains(0) for v in obs):return False
    for a,v,mult,_ in margins():
        if a>=N:
            if not a*mult*v>d:return False
        else:
            alias=d*q/((N+a)*(1-q*q).sqrt())
            if stationary:alias+=B('1e-35')
            x=obs[a].real/(N*r**a)+mult*v
            if not (-x>alias if a==225 else x>alias):return False
    return 2301**3>224381*D
def check():
    ctx.prec=384
    n=256
    d=2.**-1074
    s=[Z(0)]*n
    old=grid115.upper(s,.75,d)[1]
    new=upper(s,.75,d)[1]
    assert old<B(d)/n<new
    print('PASS binary64 underflow attack, old and true lower',old.str(6),(B(d)/n).str(6))
    for bad in [(225,.75,1),(226,1,0),(226,.75,-1),(226,float('nan'),1)]:
        try:upper([Z(0)]*bad[0],*bad[1:])
        except ValueError:continue
        raise AssertionError(bad)
    # Index and orientation test at the smallest allowed length.
    n=226
    r=B(7)/8
    c=[B(0)]*n
    c[224]=10**60
    c[225]=3*r**225-2*r**(225+n)
    e,u=upper([z*n for z in Z.dft(c,inverse=True)],r,1200)
    assert abs(e-c[225])<B('1e-40') and u>B(13).sqrt()
    print('PASS orientation, cutoff, opposite alias and arbitrary low mode')
    tab=list(margins())
    q=B(41)/1000
    r=q.root(N)
    print('radius',r.str(16))
    O=Z.dft(tuned())
    assert all(v.imag.contains(0) for v in O)
    for a,v,mult,U in tab[:2]:
        c=O[a].real/(N*r**a)
        print('index',a+4,'combined',c.str(12),'S sign boundary',(mult*abs(v)*(1 if a==225 else -1)-c).str(8))
    assert tab[0][2]*abs(tab[0][1])<B('10.23')
    assert all(mult*v>15 for a,v,mult,_ in tab[1:])
    print('PASS unique unweighted minimum at 229')
    for d in [167438,224381]:
        rows=[]
        for a,v,mult,_ in tab:
            sig=abs(v)*mult
            if a>=N:
                assert a*sig>d
                continue
            loss=d*q/((N+a)*(1-q*q).sqrt())+B('1e-35')
            rows.append((r**a*(sig-loss),a))
        v,i=min(rows,key=lambda p:float(p[0]))
        print('B',d,'limiting test bin',i,'conservative tolerance',v.str(9))
        assert all(w>B('4.34') for w,a in rows)
        for j in [225,226]:
            print('signed bin',j,'budget',rows[j-225][0].str(10))
    assert 2301**3>224381*D
    m=tab[N-225]
    assert m[0]==N
    T=N*m[1]*m[2]
    print('invisible index',N+4,'threshold',T.str(11))
    assert 224381<T<224382
    assert all(a*mult*v>T for a,v,mult,_ in tab if a>N)
    assert 2301**3>224382*D
    # Only two rows compete at the exact optimum of the full-data box.
    d=B(224381)
    lo,hi=B('.040155'),B('.040156')
    def terms(a,z):
        _,v,m,_=tab[a-225]
        T=a*m*abs(v)
        assert T<d
        e2=sum((a*z**l/(a+N*l))**2 for l in range(1,13))
        e=(e2+B(0,(z**26/(1-z**2)).upper())).sqrt()
        return T,e*(d**2-T**2).sqrt()
    def tol(a,z):
        T,C=terms(a,z)
        return z.root(N)**a*(T-C)/a
    # The far row is increasing until hi, the near row decreasing after lo
    # while its bracket is positive. Derivative tests do not divide by q.
    T,C=terms(225,lo)
    assert 225*T<(N+225)*C
    T,C=terms(2047,hi)
    assert 2047*T>(2047+N/(1-hi**2)**2)*C
    assert tol(225,lo)>tol(2047,lo) and tol(225,hi)<tol(2047,hi)
    assert tol(2047,lo)>B('4.3981') and tol(225,lo)<B('4.3984')
    for a in range(226,2047):
        T,C=terms(a,hi)
        assert lo.root(N)**a*(T-C)/a>B('4.3984')
    print('PASS optimal box q in (.040155,.040156), tolerance (4.3981,4.3984), active bins 225 and 2047')
    # Zero or tiny full data, large low modes, and exact sign-boundary attacks.
    c=[B(0)]*N
    c[224]=10**50
    def samples():return [N*val for val in Z.dft(c,inverse=True)]
    assert certify(samples(),224381)
    assert not certify(samples(),224382)
    assert certify([z-g for z,g in zip(samples(),tuned())],224381,True)
    assert not certify(samples(),224381,True)
    for i,y in [(225,11),(226,-16)]:
        c[i]=y*r**i
        assert not certify(samples(),224381)
        c[i]=0
    print('PASS large low mode, stationary cancellation fixture, two wrong signs, hidden mode guard')
    # Derivative bound on the tail suffices even with an unbounded favorable head.
    c[226]=10**25*r**226
    assert certify(samples(),224381)
    print('PASS tail-only bound, favorable head exceeds total derivative budget')
    from fractions import Fraction as F
    from math import factorial
    b=4503063780
    assert F(1006,1000)>(1+F(1,N))**11
    assert 5*10**13<F(55,1000)*b*F(1006,1000)**2050
    assert 10**93<F(55,1000)*b*F(11,10)**2050
    assert 17*10**37*factorial(10)<F(55,1000)*b*prod(range(2040,2051))
    assert (F(11,100)*N*(N+1)*(N+2)/D)**2*(1+F(N,15))<216316**2
    print('PASS contour to normalized tail .11, projected derivative below 216316')
    print('No physical stationary sample or small derivative bound supplied.')
if __name__=='__main__':check()
