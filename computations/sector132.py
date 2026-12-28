"""Sector bounds on the two Cramer multipliers, with the exact determinant factorization."""
from pathlib import Path as P
from hashlib import sha256
import wide118 as w
from flint import acb as C,arb as B,ctx
assert __debug__ and sha256(P("wide118.py").read_bytes()).hexdigest()=='89c162875c70a713d9c820be32cf7b71a20a20b73ef24d9a7a2e1df6961b22bc'
def rates(D,detlow,rad,N):
    # The lower half follows by conjugation.
    c=B('.957504').tanh()
    e=B('.012443')*100*D+B('1e-7')
    # |cosh(x+iy)| >= cos y, integrate the derivative of tanh.
    eta=e/(e.cos()**2)
    out=[]
    for i in range(N):
        eps=D*C(B(2*i+1,1)/(2*N)).exp_pi_i()
        h=(1-eps).log()/2
        out.append((h,-h.exp()))
    def coeff(n):
        u=[B(0) for _ in range(4)]
        for h,z in out:
            q=((n-1)*h).exp()*(-1)**(n-1)
            x=z*q
            den=detlow*abs(1-q)*(1-rad*abs(x*z))
            assert den>0,n
            V=abs(x-1)/den
            W=(abs((2+c)+(2-c)*x)+eta*abs(x-1))/den
            for j,f in enumerate((V,V*abs(x),W,W*abs(x))):u[j]=max(u[j],f.upper())
        return u
    return coeff
def run(a,D,s,grid=32):
    # Reuse all other integer ceilings and the verified 45-slot input.
    import inspect
    code=inspect.getsource(w.chart)
    u=code[:code.index("    # Fixed")]+"    rates132=rates(D,detlow,rrad,grid)\n"+code[code.index("    # Fixed"):]
    u=u[:u.index("            an=up(fq*")]+'''            va,vx,wa,wx=rates132(n)
            va,vx,wa,wx=min(fq.upper(),va),min((fq*xmax).upper(),vx),min(fp.upper(),wa),min((fp*xmax).upper(),wx)
            bminus=(sum(l*k for l,k in zip(Hm,tools))+(R('1.55')+R('1.18')*(qq+4))*j)/S
            bplus=rrad*(sum(l*k for l,k in zip(Hp,tools))+(R('1.55')+R('1.18')*(pp+4))*j)/S
            an=up(va*bminus+vx*bplus+(va*vv0+vx*vv1)*at/S)
            tn=up(wa*bminus+wx*bplus+(va*uu0+vx*uu1)*at/S)
'''+u[u.index("        A.append(an)"):]
    ns={**vars(w),'rates':rates,'grid':grid}
    exec(compile(u,'sector132','exec'),ns)
    return ns['chart'](D,s,2001,w.low(a,D))
if __name__=='__main__':
    w.inputs()
    a=w.seed()
    cap=run(a,'.0028','.03085',56)
    c0=w.chart('.006','.036',870,w.low(a,'.006'))
    assert cap<B('.207') and c0<B('.181')
    print('PASS spatial 2001 and 870',cap.str(12),c0.str(10))
    M=21000;J=2450
    b=B('.03083')
    x=B(J)/(4096*M)
    u=B('.001')
    h=x/(1-x)
    d=(1-2*(1-u).log())/(1-2*h)
    assert (b*b+h)*d*(d*h).exp()<u
    assert (b*b+h)*2*(d*h).exp()/(1-u)/(1-2*h)<B('.002')
    assert b/(1-u).sqrt()<B('.03085') and cap/(1-x/B('.0028'))<B('.22')
    assert B('1.155')/(b*B(M).sqrt())<B('.30')
    assert B('2.4')*B('1.187')**2+B('1.75')*J/4096+B('.05')<5
    assert 320-308-5==7 and 7*(J-6)>6*J and 308+1<312
    assert 1000-308-5==687 and 687*(M-600)>600*M
    assert 2*100/(1-B('.30'))<1200
    assert 2*309*B('1.5e10')/B('.81')<B('1.15e13')
    print('PASS tube exponents and scalar inequalities')
    from math import factorial
    for k in range(228,309):
        eta=(B(M)/J)**(k+5)*2*M*(B('1.155')/(b*B(M).sqrt()))**2002
        assert 9*eta<B('1e-56') and 18*eta*B('1.15e13')<B('1e-600')
        f=(2*B.pi()**2)**k/(factorial(k-3)*226*227*B('4503063779'))
        cost=f*4096**k*18*88008*eta/B('.81')
        if k>=304:print('k',k,'infinite replacement allowance',cost.str(9))
        assert cost < B('.003')
        if k<=307: assert cost < B('1e-6')
    print('PASS remote replacement through k=308')
