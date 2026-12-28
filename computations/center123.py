"""Sharper observations conditional on the midpoint arithmetic model of Sections 687-688."""
from third123 import *
from project122 import bounds,ff,ctx,B
if not __debug__:raise RuntimeError
def response():
    ns={}
    s=Path('infinity100.py').read_text()
    exec(s[:s.index("print('PASS transformed")],ns)
    a=ns['a']
    c=a.tanh()
    mat=[B(1),B(1),c,c-2*a]
    def norm(u):return max(abs(u[0])+abs(u[1]),abs(u[2])+abs(u[3]))
    def convert(u):
        return [t/ns['det'](mat) for t in ns['mul'](ns['adj'](mat),u)]
    assert norm(convert(ns['P0']))+B('.024')*norm(convert(ns['P1']))<B('1.4')
    assert 1/B('.95')**2<B('1.11')
    s=B(0);g=B(1)
    for j in range(2450,21000):
        s+=g
        g*=1+B('2.4')*B('1.10')/(j-32)+B('1.75')/2**17+B('.05')/2450
    print('partial sum',s.str(10),'product',g.str(10))
    assert s<2800000 and B('1.1')/(1-B('1.1')*(28*B(2)**-17+B('.04')/2450))<B('1.11') and g<560
    return Q('1.4')*(560*4*Q('1e-1150')+Q('1.11')*2800000*Q('1.11e-1130'))
def read():
    pts,y=data()
    table=phases()
    ctx.dps=105
    dJ=response()
    other=3000*Q('1e-1130')
    fold=Q('1e-1120')
    debit=88000*dJ+77000000*other+Q('4.008')*fold+8*max(dJ,other,fold)
    assert debit<Q('8e-1119')
    scale=Q('8.01e-1119')
    b=Q('4503063780.4878928094')
    b0,b1=b-Q('1e-8'),b+Q('1e-8')
    out={}
    for n in range(241,252):
        k=n-1
        dot=cost=0
        for j,(u,v) in enumerate(pts):
            p,q=table[(j*k)%N]
            dot+=u*p+v*q
            cost+=abs(p)+abs(q)
        noise=(scale*Q(cost,N*D)+Q('1e-1280'))/rho**k
        cut=Q(21000,2450)**(k+33)*10**9*21000*(Q('1.156')/(Q('.0259')*Q('144.9')))**2002*18*88008*(k+1)/Q('.81')
        alias=Q('2e-55')*a**429/(1-a**429)
        err=noise+4096**k*(cut+alias)
        center=(-1)**k*(Q(dot,N*D*D)/rho**k+sum(c/(n-l) for l,c in enumerate(y))/2)
        h=isqrt(n*10**40)
        up=Q('.15443108733')*10**20/(n*h*Q('.202895118378028313')**n)
        lo=Q('.15060864')*10**20/(n*(h+1)*Q('.20290')**n)
        wl=(2*piLo**2)**k/(factorial(n-4)*227*226*b1)
        wh=(2*piHi**2)**k/(factorial(n-4)*227*226*b0)
        def val(f):return B(f.numerator)/f.denominator
        x=val(wl).union(val(wh))*val(center+lo-err).union(val(center+up+err))
        m=n-2
        d=x*(227*226)/(m*(m-1))-bounds(m)[0]
        print(n,x.lower().str(9),x.upper().str(9),d.lower().str(9),d.upper().str(9))
        if n==247:assert B('29.69212')<x<B('29.69213') and B('.81505')<d<B('.81507')
        if n==248:assert B('29.39489')<x<B('29.39491') and B('.77409')<d<B('.77411')
        if n==249:assert B('29.105')<x<B('29.107') and B('.7349')<d<B('.7359')
        if n==250:assert B('22.09')<x<B('35.56')
        if n==251:assert x.contains(0)
        out[m]=d
    from green123 import phi,q
    for j,h,l in [(246,1620,442),(247,1665,454)]:
        seed=phi(j)*out[j]
        best=(q(j+18)+seed)/3
        peak=(q(j+36)+seed)/18
        assert h<best<h+1 and l<peak<l+1
        for m in range(j+2,600,2):
            n=(m-j)//2
            if n!=9: assert (q(m)+seed)/B(n).sqrt()>best
            if n!=18: assert (q(m)+seed)/n>peak
        assert B('.99')*phi(600)/600>best
        print('refined anchor',j,'square norm',best.str(7),'supremum',peak.str(7))
    for m in range(245,248):
        v=phi(m)*out[m]-phi(m-2)*out[m-2]
        assert -2<v<0
        print('difference',m,v.str(5))
    return out
if __name__=='__main__': read()
