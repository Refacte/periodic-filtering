"""Unvalidated diagnostic. Complex orbit coefficients through finite-jet projection.
Run in the edition folder. Every midpoint and truncation here is exploratory.
"""
from flint import acb as Z, arb as R, acb_series as S, ctx
from prefix113 import initial
from fold105 import calc
import sys
from pathlib import Path
def m(z):
    assert z.prec>=ctx.cap
    return S([x.mid() for x in z.coeffs()[:ctx.cap]])
def pole(z):
    return S([z[j] for j in range(1,ctx.cap)])
def compose(f,s):
    y=S([]);d=S([])
    for c in f[::-1]:
        d=d*s+y
        y=y*s+c
    return m(y),m(d)
def logeq(u,h,si):
    z=-h*u
    t=S([])
    for k in reversed(range(ctx.cap)):t=z*t+R(1)/(k+1)
    return u*t+si*((1+h*u).log()-u.log())
def root(X,h,si):
    u=S([X])
    for _ in range(11):u=m(u-(logeq(u,h,si)-X)*(1+h*u)/(1-si/u))
    return u
def proj(offset,H,N,a,h,si,out):
    z=Z(offset,-H)
    s=m((-1)**N/root(z+N,h,si).sqrt())
    A,T=(compose(f,s)[0] for f in out)
    c=m(1-2/(1+(2*a).exp())); r=m((-4*a).exp())
    for j in range(N-1,-N-1,-1):
        G=m((2-c)*A+(1+A)*T)
        F=m(r*calc(1+A,T,a,c,2)[0])
        T=-T
        for _ in range(10):
            v=2+c-T; w=(2+c-G)/v
            f,fw,ft,_,_=calc(w,T,a,c,-2)
            step=m((f-F)/(ft+fw*w/v))
            T=m(T-step)
            if max([abs(x) for x in step.coeffs()]+[R(0)])<R('1e-60'):break
        A=m((2+c-G)/(2+c-T)-1)
    s=m((-1)**N/root(z-N,h,si).sqrt())
    for _ in range(6):
        t,d=compose(out[1],s)
        s=m(s-(t-T)/d)
    return m(logeq(1/(s*s),h,si)-(z-N))
def pieces(K,L,bits):
    data,out=initial(K,L,R(1))
    ctx.cap=K+1
    ctx.prec=bits
    a,he,si,b,ell,y=(m(S(x)) for x in data)
    out=[[m(S(q)) for q in g] for g in out]
    h=S([0,1])*he
    return a,h,si,out,he,y
def run(K,L,N,H,bits,p):
    a,h,si,out,he,y=pieces(K,L,bits)
    pi=R.pi();i=Z(0,1)
    ans=S([])
    for j in range(p):
        u=proj(2*R(j)/p,H,N,a,h,si,out)
        ans+=u*(2*pi*i*j/p).exp()
        print('completed',j,flush=True)
    cm=m(ans*(pi*H).exp()/p)
    print('harmonic',cm[0].str(24),cm[1].str(24),flush=True)
    assert abs(cm[0]-Z('.1060943454443164712792','.0260907204060988287429'))<R('1e-12')
    print('sigma',si[0],si[1], 'position',y[0],y[1])
    cp=S([x.conjugate() for x in cm.coeffs()])
    A=2*pi**2
    # 1/h - 1/eps
    adj=pole(1/he-1)
    left=m(he*(A*(si+adj)).exp()*cp*((pi*i*y).exp()+pi*i*cm)/2)
    right=m(-he*(-A*adj).exp()*cm*(-pi*i*y).exp()/2)
    for j in range(K):print('amplitudes',j,*(x[j].imag.str(25,radius=False) for x in [left,right]))
if __name__=='__main__':
    run(*map(int,sys.argv[1:]))
