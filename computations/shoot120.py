"""One validated real scalar descent of the degree-2001 replacement, not a mesh coefficient."""
from flint import arb as B,ctx
from branch120 import model,solve,node
from nodes120 import raw,compose
from prefix114 import mm,inv,mv
from fold105 import calc
from recover119 import get
from pathlib import Path
import sys
if not __debug__:raise ValueError
def seed():
    y,_,_=get()
    m=model()
    ctx.dps=1550
    z=node(0,768,B('.00015'))
    x,b,h=solve(z,m,1500)
    assert x.imag.contains(0) and b.imag.contains(0)
    a=x.real;sig=(2*b.real-1)/h.real
    r=z.real
    Y=sum(t*r**i for i,t in enumerate(y))
    assert sum(abs(t)*B(2)**(-12*i) for i,t in enumerate(y))<2
    assert abs(a)<1 and abs(sig)<2
    H=h.real
    m=21000
    def tfunc(v):
        U=((H*v).exp()-1)/H
        return v-m-Y-sig*(U.log()-H*v),1-sig/U
    v=B(m)
    for i in range(11):
        f,g=tfunc(v);v=(v-f/g).mid()
    e=B('1e-1250')
    assert abs(v-m)<30 and abs(tfunc(v)[0])<e/2
    assert abs(tfunc(B(m,32))[1]-1)<B('.01')
    s=(((H*(v+B(0,e))).exp()-1)/H).rsqrt()
    W=B('.00265')
    assert abs(s)<W
    L=1031
    row=compose(z,b,h,raw(z,x,L),W)
    omission=B('.131')*(W/B('.026'))**(L+1)
    assert omission<B('1e-1015')
    def at(row):
        u=B(0)
        for v in reversed(row):
            assert v.imag.contains(0)
            u=u*(s/W)+v.real
        return u+B(0,omission)
    A,T=map(at,row)
    assert max(A.rad().upper(),T.rad().upper())<B('1e-1000'),(A.rad().str(7),T.rad().str(7))
    print('PASS scalar start at 21000, radius <1e-1000',A.str(14),T.str(14),flush=True)
    return A,T,a
def norm(M):return max((abs(M[0])+abs(M[1])).upper(),(abs(M[2])+abs(M[3])).upper())
def shot(A,T,a,stop=2450):
    # Bounds in the original physical components. Block gains only use outward ball arithmetic.
    ctx.dps=906
    c=a.tanh();R=(-4*a).exp()
    d,e=A.mid(),T.mid()
    assert abs(a-B('.9575'))<B('.001') and B('.74')<c<B('.75')
    assert abs(d)<B('.05') and abs(e)<B('.05')
    assert max(abs(A-d).upper(),abs(T-e).upper())<B('1e-999')
    I=B(1),B(0),B(0),B(1)
    prod=I;rad=B('1e-999');err=B(0)
    V=B('1e-780')
    assert 2*B(10)**11*V**2<B('1e-900') and B(10)**11*V<B('.1')
    for j in range(20999,stop-1,-1):
        G=(2-c)*d+(1+d)*e
        f,p,q,_,_=calc(1+d,e,a,c,2)
        F=R*f
        H=(c-2-e,-1-d,R*p,R*q)
        t=-e
        for prec in (33,51,86,157,294,562,906,906,906):
            ctx.dps=prec
            v=2+c-t
            w=(2+c-G)/v
            g,u,h,_,_=calc(w,t,a,c,-2)
            t=(t-(g-F)/(h+u*w/v)).mid()
        w=((2+c-G)/(2+c-t)).mid()
        g,u,h,_,_=calc(w,t,a,c,-2)
        res=(2+c)*(w-1)-w*t+G,g-F
        J=(2+c-t,-w,u,h)
        assert abs(w-1)<B('.05') and abs(t)<B('.05')
        assert J[0]*J[3]-J[1]*J[2]<0
        K=inv(J)
        assert norm(K)<100 and max(abs(u).upper() for u in res)<B('1e-880')
        # Polynomial input x_i=(w-1,t) is retained exactly.
        d,e=w-1,t
        assert d.is_exact() and e.is_exact()
        U=mm(K,H)
        ctx.prec=200
        u0=norm(U)
        assert u0<20
        if j%2:
            old=err
            prev=U
            err=(u0*err+B('1e-876')).upper()
        else:
            err=(norm(mm(U,prev))*old+(1+u0)*B('1e-876')).upper()
        prod=mm(U,prod)
        test=(norm(prod)*rad+err).upper()
        assert test<V/2,(j,test.str(5))
        if j%64==0 or j==stop:
            rad=test;prod=I;err=B(0)
        if j in (20936,20000,15000,10000,5000,stop):
            print('site',j,d.str(14),e.str(14),'error',test.str(6),flush=True)
        ctx.dps=906
    assert rad<B('1e-850')
    for val in (d,e):
        # Round the certified answer and check the serialized enclosure.
        txt=(val+B(0,rad)).str(857,more=True)
        assert B(txt).contains(val+B(0,rad)) and B(txt).rad()<B('1e-850')
        print('endpoint',txt)
    print('PASS scalar regular branch, final absolute error <1e-850',flush=True)
    return d,e,rad
if __name__=='__main__':
    A,T,a=seed()
    shot(A,T,a)
