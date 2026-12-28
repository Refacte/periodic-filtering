"""Small-u weighted curvature. Run in the edition root."""
from familycheck120 import get,B,ctx,S,sign
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
M=13100
def make():
    ctx.cap=232
    ctx.prec=1650
    tau=2*B.pi()
    a=B(1)
    E=S([1])
    for i in range(1,232):
        a=a*tau/(i+1)
        E[i]=a
    def jets(f):
        return f,f.derivative(),f.derivative().derivative()
    return jets(E.log()-S([0,tau])),jets(E.rsqrt())

def test(lo,hi,data,base,bottom=False):
    ctx.prec=210
    ctx.cap=230
    Y,sigma,rows=data
    L,D=base
    tau=2*B.pi()
    h=hi*hi/M
    l=lo*lo/M
    b=1/(-h.log()-3)
    assert h<1/B(M) and 0<b<B('.1')
    assert all(f.prec>=230 for f in [*L,*D])
    # z.d remains 2/M at both endpoints. The final d is affine in beta.
    beta=B(0) if bottom else b
    class J:
        def __init__(s,a,f=0,d=0):
            s.a,s.f,s.d=a,f,d
        def __add__(s,x):
            return J(s.a+x.a,s.f+x.f,s.d+x.d)
        def __mul__(s,x):
            return J(s.a*x.a,s.a*x.f+s.f*x.a,s.a*x.d+2*beta*s.f*x.f+s.d*x.a)
        def apply(s,y,a,b):
            return J(y,s.f*a,s.d*a+beta*s.f*s.f*b)
        def comp(s,j):
            return s.apply(*[g(s.a) for g in j])
    u=J(lo.union(hi),B(1),B(0))
    q=J(l.union(h),2*u.a/M,2*beta/M)
    z=J((-h*h.log()).union(-l*l.log() if lo>0 else B(0)),
        (2*hi*(-h.log()-1)/M).union(2*lo*(-l.log()-1)/M if lo>0 else B(0)),2/B(M))
    def pw(j):
        p=[J(B(1),B(0),B(0))]
        for k in range(1,229):p.append(p[-1]*j)
        return p
    def join(p):
        return J(*[S([getattr(a,t) for a in p]) for t in ('a','f','d')])
    r=pw(q*J(tau))
    rs=pw(q*J(65536*tau))
    def apply(p,r):
        return join([r[i]*J(p[i]) for i in range(63)])
    y=apply(Y,r)
    sig=apply(sigma,rs)
    e=join([J(B(0))]+[r[i-1]*J(1/B(i)) for i in range(1,230)])
    def op(p):
        return 1+q.a*y.a+sig.a*(z.a+q.a*(p.log()+L[0](e.a*p)))
    p=S([1])
    for j in range(10):p=op(p)
    for j in range(10):
        p=S([B(p[i].mid(),p[i].rad()*B("1.05")+B('1e-18')) for i in range(230)])
        t=op(p)
        if all(p[i].contains(t[i]) for i in range(230)):break
        p=t
    else:raise ValueError("no inclusion")
    assert abs(p[0]-1)<B('.005') and p.prec>229 and t.prec>229
    # The implicit derivative coefficient is 1/R in either differentiated equation.
    def mapped(v):
        return q*y+sig*(z+q*(v.apply(p.log(),1/p,-1/(p*p))+(e*v).comp(L)))
    R=1/(1-sig.a*q.a*(1/p+e.a*L[1](e.a*p)))
    v=J(p)
    v.f=mapped(v).f*R
    v.d=mapped(v).d*R
    w=p.rsqrt()
    ss=v.apply(w,-w/(2*p),3*w/(4*p*p))*(e*v).comp(D)
    s=J(-1/B(M).sqrt())*u*ss
    for row in rows:
        g=J(S([]),S([]),S([]))
        for c in row[:0:-1]:g=g*s+apply(c,rs)
        out=g*ss
        assert out.a.prec>229 and out.f.prec>229 and out.d.prec>229
        tol=B('1e-7' if bottom else '2e-4')
        assert all(out.d[i]*sign(i)*(1 if i else -1)>tol for i in range(230))
        assert all(out.a[i]*sign(i)>B('.00001') for i in range(230))
    print("PASS beta",("0" if bottom else "upper"), "460 rows on",lo.str(6),hi.str(6))
def charges():
    ctx.prec=185
    a=B(".009")
    # For 0<|w|<=1 in the right half-plane, multiply logarithms by |w|^2.
    assert B(M).log()+B.pi()<22 and B(M).log()+B.pi()-(1-a).log()+24<38
    assert 2*B(M).log()>2
    assert 3*B(3)/64<1
    h=B('5.4')
    rho=h/M
    H=(2*B.pi()/h)**229
    assert 12/((1-a)*M)<B(".0305")**2
    assert (12/(1-a)).sqrt()*12*B('5.46').exp()/(2*(1-a)*M)<B(".4")
    delta=(B("1e-36")+76*(100*rho)**63/(1-100*rho))/B(".997")
    omit=B(M).sqrt()*B(".207")*((rho/B(".007"))**63+(B(".0305")/B(".040"))**270)/(1-rho/B(".007"))
    assert (omit+200*delta)*H<B("1e-15")
    assert (B(29)/64)**2*(B(".002")-B("1.8e-14"))>B(".0001")
    assert 2*B(M)>M+4
    assert B(64)/29*B(M).sqrt()/(M+4)**B("1.5")>B(".0001")
    assert B(".0001")*B(".0001")**2>4*B("3.02e-113")
    print("PASS second derivative debit, odd-site spacing and tube comparison")
if __name__=='__main__':
    data=get()
    base=make()
    charges()
    for j in range(6):
        for bottom in (True,False):
            test(B(j)/64,B(j+1)/64,data,base,bottom)

