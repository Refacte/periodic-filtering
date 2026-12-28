"""Lift the identified physical parameters to high precision at nonzero complex mesh."""
from flint import acb as C,arb as B,ctx
from pathlib import Path
import signs104 as sg
import contextlib,io,hashlib
if not __debug__:raise ValueError
def model():
    # Regenerate the three validated series from the existing proof.
    s=Path('signs104.py').read_text()
    assert s.count('    rho=scale**2')==1
    ns=dict(vars(sg))
    with contextlib.redirect_stdout(io.StringIO()):
        exec(s[:s.index('    rho=scale**2')]+'    return R,X,A,K,beta,scale\n',ns)
        R,X,A,K,beta,scale=ns['run']()
    assert all(m.bound()<20 for m in (X,A,K,beta))
    assert all(m.e<B('1e-22') for m in (X,A,K,beta))
    return R,X,A,K,beta,scale
def box(r):
    a=B(0,r)
    return C(a,a)
def coarse(z,models):
    R,X,A,K,b,scale=models
    # Includes either parity when the square root argument lies on the negative real axis.
    u=1-(1+z/R).sqrt()
    t=((-u).sqrt()*C(0,1) if u.real<0 else u.sqrt())/scale
    assert abs(t)<B('.04')
    def val(y):
        v=C(0)
        for j in reversed(range(20)):v=v*t+y.p[j]
        return v+box(y.e+20*abs(t)**20)
    return tuple(val(m) for m in (X,A,K,b))
def cycle(x,a,k):
    def side(w,sign):
        b=1+w
        p=k*(1-w)+sign
        e=(x*b).exp()
        g=(e+1/e)/2
        f=(e-1/e)/(2*b)
        d=(x*g-f)/b
        y=(x*k*w).exp()
        h=g+p*f
        return y*h,y*(x*b*f-k*f+p*d+x*k*h),y*((1-w)*f+x*w*h)
    r=(-4*x).exp()
    def row(w):
        h,d,j=side(w,-2)
        g,l,t=side(-w,2)
        return h-r*g,d+r*l,j-r*t
    h,p,q=row(a)
    f,t,v=row(-a)
    return h,f,p,q,-t,v
def solve(z,models,digits):
    x,w,k,b=coarse(z,models)
    mu=(1-z).sqrt()
    d=B(10)**-digits
    u=x.mid()
    for j in range(10):
        f,g=sg.scalar(u,mu)
        u=(u-f/g).mid()
        if abs(f)<d:break
    f,g=sg.scalar(u,mu)
    assert abs(x-u)<B('1e-18')
    assert abs(1-sg.scalar(u+box(B('1e-18')),mu)[1]/g)<B('.1')
    assert abs(f/g)<d/2
    x=u+box(d)
    a,l=w.mid(),k.mid()
    for j in range(10):
        f,h,p,q,t,v=cycle(x.mid(),a,l)
        inv=1/(p*v-q*t)
        a,l=(a-(v*f-q*h)*inv).mid(),(l-(p*h-t*f)*inv).mid()
        if abs(f)+abs(h)<d:break
    dd=10**10*d
    f,h,p,q,t,v=cycle(x,a,l)
    inv=1/(p*v-q*t)
    assert (abs(v*f-q*h)+abs(p*h-t*f))*abs(inv)<dd/2
    r=B('1e-17')
    assert abs(w-a)<r and abs(k-l)<r
    _,_,P,Q,T,V=cycle(x,a+box(r),l+box(r))
    assert abs(1-(v*P-q*T)*inv)+abs((v*Q-q*V)*inv)<B('.1')
    assert abs(1-(p*V-t*Q)*inv)+abs((p*T-t*P)*inv)<B('.1')
    a+=box(dd);l+=box(dd)
    # The second multiplier follows from the determinant of the two-step derivative.
    M=sg.mult(x,a,l)
    H=-(1-z).log()
    assert abs(b-B('.5'))<B('.01') and abs(H)<B('.001')
    assert abs(M-1)<B('.01') and abs((8*x).exp()/M-1)>1
    be=H/M.log()
    assert abs(be-b)<B('1e-18')
    return x,be,H
def node(j,N,r):
    assert 0<=2*j<=N
    if j==0:return C(r)
    if j*2==N:return C(-r)
    if j*4==N:return C(0,r)
    return r*C(B(2)*j/N).exp_pi_i()
def batch(digits=1250,N=768,rho='.00015'):
    m=model()
    ctx.dps=digits+30
    for j in range(1+N//2):
        z=node(j,N,B(rho))
        x,b,h=solve(z,m,digits)
        assert max(u.rad().upper() for u in (x,b,h))<B(10)**(30-digits)
        yield j,z,x,b,h
if __name__=='__main__':
    for j,z,x,b,h in batch():pass
    print("PASS 385 complex mesh representatives at radius .00015, rate and exponent errors below 1e-1220")
