"""Validated recovery for full or tail-only derivative budgets.
Run python -B posterior117.py from the edition directory. All input samples
must enclose the actual readings, with angles increasing from 0. An interval
budget means its upper endpoint is the allowance. The tail starts at N.
"""
from oracle116 import B,Z,ctx,inputs,margins,D,N
from posterior116 import Inconsistent
if not __debug__:raise RuntimeError('enable assertions')

class Unresolved(ArithmeticError):
    """Try more precision, exact data or more terms in the alias norm."""
def posterior(samples,radius,derivative,terms=24,tail=False):
    """Return a cost enclosure and a function enclosing feasible coordinates.
    For full energy require a compatibility certificate. The sample boxes
    here are independent, subject to conjugate symmetry. Tail-only energy
    imposes no constraint on real data because all heads are free.
    """
    s,r,b=inputs(samples,radius,derivative)
    if type(terms)!=int or terms<1:raise ValueError('need positive term count')
    if type(tail)!=bool:raise ValueError('tail must be a boolean')
    n=len(s)
    def shared(x,y):
        if not x.overlaps(y):
            raise Inconsistent('no symmetric readings in sample boxes')
        for z in (x.mid(),y.mid(),x.intersection(y).mid()):
            if x.contains(z) and y.contains(z):return
        raise Unresolved('uncertain symmetric witness')
    for j in range(n//2+1):
        x,y=s[j],s[-j]
        if j==0 or 2*j==n:
            if not x.imag.contains(0):
                raise Inconsistent('self-conjugate reading cannot be real')
        else:
            shared(x.real,y.real)
            shared(x.imag,-y.imag)
    obs=Z.dft(s)
    if any(not z.is_finite() or not z.imag.contains(0) for z in obs):
        raise Unresolved('DFT enclosure')
    q=r**n
    rows={}
    loss=B(0)
    for j in range(225,n):
        y=j*obs[j].real/(n*r**j)
        w=sum((j*q**l/(j+n*l))**2 for l in range(1,terms+1))
        # Every omitted term is bounded by q^(2t+2) times the
        # reciprocal square. Integrate starting at t for the second bound.
        p=(j*q**(terms+1))**2
        rem=(p/(n*(j+n*terms))).upper()
        if q<1:rem=rem.min((p/((j+n*(terms+1))**2*(1-q*q))).upper())
        half=rem/2
        e=w+B(half,half.upper())
        if not y.is_finite() or not e.is_finite() or not 1+e>0:
            raise Unresolved('row enclosure')
        rows[j]=(y,e)
        if not tail:loss+=y*y/(1+e)
    if not loss.is_finite():raise Unresolved('cost enclosure')
    if loss>b*b:raise Inconsistent('minimum cost exceeds budget')
    if not loss<=b*b:raise Unresolved('cost interval straddles budget')
    R2=(b*b-loss.lower().max(0)).upper()
    def interval(a):
        if type(a)!=int or a<225:raise ValueError('degree must be at least 225')
        l,j=divmod(a,n)
        if tail and l>=1:return B(0,b)
        if j<225:return B(0,R2.sqrt().upper())
        y,e=rows[j]
        if tail:
            center=y
            factor=e
        else:
            k=j*q**l/a
            center=k*y/(1+e)
            factor=e/(1+e) if l==0 else 1-k*k/(1+e)
        err=(R2*factor.upper().max(0)).upper().sqrt()
        out=center+B(0,err.upper())
        if not out.is_finite():raise Unresolved('coordinate interval')
        return out
    return loss,interval

def forced(samples,radius,derivative,terms=24,tail=False):
    """Sufficient sign test for H. Raise on detected incompatible data or
    unresolved compatibility. False indicates no certificate.
    """
    b=B(derivative).upper()
    _,I=posterior(samples,radius,derivative,terms,tail)
    first_free=len(samples) if tail else 226
    for a,v,m,_ in margins():
        if a>=first_free and a**3>=D*b:return True
        if not (-I(a)>=a*m*v if a==225 else I(a)>-a*m*v):return False
    return first_free<=2301 and 2301**3>=D*b

def test():
    from posterior116 import forced as legacy
    ctx.prec=384
    def grid(c):return [len(c)*z for z in Z.dft(c,inverse=True)]
    def reject(cls,*args,**kw):
        try:forced(*args,**kw)
        except cls:return
        raise AssertionError(cls)
    n=226
    r=(B(999)/1000).root(n)
    c=[B(0)]*n
    c[225]=B(27)/20*r**225/225
    samples=grid(c)
    assert legacy(samples,r,1)
    reject(Inconsistent,samples,r,1)
    assert forced(samples,r,1,tail=True)
    print('PASS legacy vacuous result reproduced, full rejected, tail accepted')
    # Close to the critical cost, force a straddling comparison with t=1.
    r=(B(1)/2).root(n)
    c[225]=B('1.032')*r**225/225
    samples=grid(c)
    reject(Unresolved,samples,r,1,1)
    assert forced(samples,r,1)
    samples[0]=Z(0,1)
    reject(Inconsistent,samples,r,1)
    print('PASS unresolved cost separated, resolved with 24 terms, asymmetry rejected')
    # Cubic exit must never skip a head, including the last one.
    r=(B(41)/1000).root(N)
    c=[B(0)]*N
    c[-1]=-200*r**(N-1)
    assert not forced(grid(c),r,1,tail=True)
    c[-1]=0
    assert forced(grid(c),r,224381,tail=True)
    assert not forced(grid(c),r,224382,tail=True)
    print('PASS unrestricted final head checked, invisible mode boundary respected')
    # Same head is harmless under a tail budget but unaffordable in total.
    c[226]=10**20*r**226
    s=grid(c)
    reject(Inconsistent,s,r,224381)
    assert forced(s,r,224381,tail=True)
    print('PASS high favorable head distinguishes full and tail hypotheses')
    # Exact bin synthesis for a polynomial with two aliases and a hidden term.
    c=[B(0)]*N
    c[0]=10**40+5*r**N
    c[225]=3*r**225-2*r**(225+N)+r**(225+2*N)
    c[226]=r**226
    s=grid(c)
    for tail in (False,True):
        cost=25*N**2+4*(225+N)**2+(225+2*N)**2
        if not tail:cost+=675**2+226**2
        _,I=posterior(s,r,B(cost).sqrt(),tail=tail)
        for a,t in ((225,675),(226,226),(N,5*N),(225+N,-2*(225+N)),(225+2*N,225+2*N)):
            assert I(a).contains(t)
    print('PASS full and tail projections enclose a polynomial with aliases')
    print('Synthetic tests only. No unknown physical data supplied.')
if __name__=='__main__':test()
