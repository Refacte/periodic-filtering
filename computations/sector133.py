"""Keep a common group of mesh angles in every row, then bound the vector-valued chart sum."""
from pathlib import Path as P
from hashlib import sha256
import wide118 as w
from flint import acb as C,arb as B,ctx
assert __debug__ and sha256(P("wide118.py").read_bytes()).hexdigest()=='89c162875c70a713d9c820be32cf7b71a20a20b73ef24d9a7a2e1df6961b22bc'
def rates(D,detlow,rad,N,first):
    # The lower half follows by conjugation.
    c=B('.957504').tanh()
    e=B('.012443')*100*D+B('1e-7')
    # |cosh(x+iy)| >= cos y, integrate the derivative of tanh.
    eta=e/(e.cos()**2)
    out=[]
    for i in range(first,first+12):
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
def run(a,D,s,first,grid=96):
    # Reuse all other integer ceilings and the verified 45-slot input.
    import inspect
    code=inspect.getsource(w.chart)
    u=code[:code.index("    # Fixed")]+"    rates132=rates(D,detlow,rrad,grid,firstarc)\n"+code[code.index("    # Fixed"):]
    u=u[:u.index("            an=up(fq*")]+'''            va,vx,wa,wx=rates132(n)
            va,vx,wa,wx=min(fq.upper(),va),min((fq*xmax).upper(),vx),min(fp.upper(),wa),min((fp*xmax).upper(),wx)
            bminus=(sum(l*k for l,k in zip(Hm,tools))+(R('1.55')+R('1.18')*(qq+4))*j)/S
            bplus=rrad*(sum(l*k for l,k in zip(Hp,tools))+(R('1.55')+R('1.18')*(pp+4))*j)/S
            an=up(va*bminus+vx*bplus+(va*vv0+vx*vv1)*at/S)
            tn=up(wa*bminus+wx*bplus+(va*uu0+vx*uu1)*at/S)
'''+u[u.index("        A.append(an)"):]
    ns={**vars(w),'rates':rates,'grid':grid,'firstarc':first}
    assert u.count('S=1<<512')==1
    u=u.replace('S=1<<512','S=1<<768')
    exec(compile(u,'sector133','exec'),ns)
    return ns['chart'](D,s,2001,w.low(a,D))
if __name__=='__main__':
    w.inputs()
    a=w.seed()
    # Every mesh value on the circle is in one closed group or its conjugate.
    for first in range(0,96,12):
        bound=run(a,'.003','.03251',first)
        print('sector',first,'to',first+12,'price',bound.str(9),flush=True)
        assert bound<B('.333')
    u=w.chart('.006','.0364',870,w.low(a,'.006'))
    assert u<B('.185')
    print('PASS secondary 870 chart at .0364',u.str(7))
    M=21000;J=2450
    b=B('.03248')
    x=B(J)/(4096*M)
    u=B('.0012')
    h=x/(1-x)
    d=(1-2*(1-u).log())/(1-2*h)
    assert (b*b+h)*d*(d*h).exp()<u
    assert (b*b+h)*2*(d*h).exp()/(1-u)/(1-2*h)<B('.0024')
    assert b/(1-u).sqrt()<B('.03251') and B('.64')/(1-x/B('.003'))<B('.65')
    assert B('1.155')/(b*B(M).sqrt())<B('.25')
    assert B('1.06')**2*B('2.30').exp()*(1+2+B('.8')+B('.65'))*B('1.03')<100
    assert 2*((2+B('.8'))*B('.65')+B('1.65')*B('.65'))<100
    print('PASS remote shift and independent residual')
    a0=B(1)/4096
    print("PASS sector certificate")
