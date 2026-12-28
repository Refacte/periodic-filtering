"""Terminal coefficients recovered at a far cutoff. Run from the edition root."""
from transpose118 import inp
from chain117 import unpack
from prefix114 import norm
from flint import arb as B,arb_series as S,ctx
import json
if not __debug__:raise ValueError
K=229
def get():
    data,rows=unpack(inp('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8'))
    buf=json.loads(inp('jets118.gz','c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb',True))
    assert buf[-1][0]==0
    ctx.prec=340
    y=[(B(c).mid()*2**(18*i)) for i,c in enumerate(buf[-1][1])]
    assert len(y)==63
    ctx.prec=1450
    assert all(len(row)==270 and all(z.prec>=63 for z in row) for row in rows)
    return y,data[2],rows
def rescale(q,t):
    return S([q[i]*t**i for i in range(63)])
def time(m,Y,sig,l):
    # v/m=V, z=h*m, E(t)=(exp(t)-1)/t. Series arithmetic is in epsilon/l.
    z=S([0]+[m*l**i/i for i in range(1,K+2)])
    # Remove the extra power of the formal variable analytically.
    def quotient(w):
        ctx.cap=K+2
        zz=S([0]+[m*l**i/i for i in range(1,K+2)])
        a=zz*S(w.coeffs())
        p=a.exp()
        assert p.prec>=K+2 and a[0].is_zero()
        ctx.cap=K+1
        return S([p[i+1] for i in range(K+1)])/S([zz[i+1] for i in range(K+1)])
    # Constant coefficient from the exact fixed point at epsilon=0.
    t=B(1)
    for i in range(85):t=(1+(Y[0]+sig[0]*(m*t).log())/m).mid()
    assert abs(t-1)<B('.002') and abs(1+(Y[0]+sig[0]*(m*t).log())/m-t)<B('1e-305')
    V=S([t+B(0,'2e-305')])
    for i in range(8):
        U=quotient(V)
        R=V-1-(Y+sig*((m*U).log()-z*V))/m
        V=V-R/(1-sig/(m*U))
        assert V.prec>K
    U=quotient(V)
    R=V-1-(Y+sig*((m*U).log()-z*V))/m
    assert R.prec>K and all(R[i].contains(0) for i in range(K+1))
    return (-1)**m*(m*U).rsqrt()
def compute(m,inputs):
    y,sigma,rows=inputs
    l=2*B.pi()/m
    ctx.cap=K+1
    Y=rescale(y,l)
    sig=rescale(sigma,l*65536)
    s=time(m,Y,sig,l)
    fields=[]
    for row in rows:
        p=S([])
        for z in row[::-1]:p=p*s+rescale(z,l*65536)
        assert p.prec>K
        fields.append(p)
    return fields
def compare(m,dr):
    # Scalar analytic projection, then a separate unscaling of the infinite tube.
    rho=B(5)/m; z=B('5.04')
    assert m>=13100 and B('1.005')*5/(1-rho)<z
    assert z/(1-(-B(1)).exp())<8
    assert (B('.5').exp()*(z/2)/(z/2).sin())<8
    assert -(3-B(1).exp()).log()+9*z.log()<16
    assert 3+2*(B(m).log()-B('.995').log()+16)<B('.005')*m
    assert 8/(B('.995')*m)<B('.025')**2 and 16/(B('.995')*m)<B('.002')
    sig=2*(rho/B('.01'))**63/(1-rho/B('.01'))
    assert B('1.934')+sig<2
    assert B(m).log()-B('.995').log()+16<27
    assert max(B(i)*(B(25)/26)**(i-1)/B('.026') for i in range(1,270))<376
    delta=(dr+sig*27)/B('.998')
    assert delta<1
    assert 1/(2*B('.995')*m)*B('.025')*8*z.exp()<B('.002')
    # Low chart through degree 269, value norm <1 on .026.
    omitted=B('.207')*((rho/B('.007'))**63+B('.625')**270)/(1-rho/B('.007'))
    scale=2*B.pi()/5
    inflated=(omitted+500*B('.002')*delta)*scale**229
    tube=3*B('1e9')*m*(B('1.187')/(B('.038')*B(m).sqrt()))**642*(2*B.pi()*4096/2450)**229
    print('errors',m,'scalar',inflated.str(6),'moving',tube.str(6))
    return inflated+tube
def certify(m,inputs,dr,power,err):
    ctx.prec=1450
    assert B(5)/m<=B(2)**(-power)
    ctx.cap=63
    y,sig,rows=inputs
    assert norm(rescale(y,B(5)/m))<2
    assert all(sum(norm(rescale(z,B(5)*65536/m))*B('.026')**i for i,z in enumerate(row))<1 for row in rows)
    tol=compare(m,B(dr))
    assert tol<B(err)
    a,t=compute(m,inputs)
    out=[]
    for j in range(230):
        u,v=a[j]+B(0,tol),t[j]+B(0,tol)
        if not (abs(u)>0 and abs(v)>0):raise ArithmeticError(m,j,u,v)
        for w in (u,v):assert w.rad()<B(err)
        texts=[w.str(45,more=True) for w in [u,v]]
        assert all(B(txt).rad()<B(err) and B(txt).contains(w) for txt,w in zip(texts,[u,v]))
        out.append([str(j),*texts])
    print('PASS physical site',m,'two components, all slots isolated to',err)
    print('slot A T in powers of epsilon*m/(2*pi)')
    for row in out:print(*row)
if __name__=='__main__':
    data=get()
    certify(21000,data,'1.61e-50',12,'2e-27')
    certify(13100,data,'1e-36',11,'1e-13')
