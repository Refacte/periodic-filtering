"""Independent subdivision for 216 and model checks for the two-point problem."""
from flint import arb as B, ctx
from fractions import Fraction as Q
if not __debug__:raise RuntimeError
ctx.dps=65
H=B('6.382e-6')
M=21000
J=2450
N=50000000
# In place of a numerical integration of the bridges, work backwards with
# the full positive affine majorants, including a separate transition step.
for m,g in [(106,'1.167e-7'),(107,'2.33e-8')]:
    a=B(g)
    rho=B('6381510e-12')
    assert rho*(B(2*m)/429).cos_pi()-rho*rho/(2*(1-rho))>a
    W=H/(a*N-32*H).expm1()
    multiple=2001 if m==106 else 1001
    base=B('.0179' if m==106 else '.0259')
    k=(1+B('1e-5')+B('2.4')*W)*(-(a-H*B('.00004'))*multiple).exp()
    assert k<B('.999996')
    assert (1+B('1e-5')+B('2.4')*W)*(-(a-H*B('.00004'))*1001).exp()<1
    end=B('1e11')*(W/base**2)**multiple
    marks=[21000]
    for stop in [100000,970000,1100000,N]:
        while marks[-1]<stop:
            i=marks[-1]
            marks.append(min(stop,i+(37 if i<1100000 else i//240)))
    ma=B(0)
    for l,r in reversed(list(zip(marks,marks[1:]))):
        q=H*(r+32)/2
        u=H/(a*l-32*H).expm1()
        if q<B.pi():u=u.min(q/((l-32)*q.sin()))
        ma=ma.max(u)
        long=m==106 and l>=100000
        w=B('.0179' if long else '.0259')
        e=400000*(u/w**2)**(2001 if long else 1001)
        end=(end+(r-l)*e)*((B('1e-5')+B('2.4')*u)*(r-l)).exp()
        if long and l==100000:end+=4*B('.090')*(u/B('.018')**2)**1001
    val=3*B('4.68e10')*end
    print(m,len(marks)-1,'spatial',ma.sqrt().str(8),'physical',val.str(8))
    assert ma<B('.0074' if m==106 else '.0171')**2
    assert val< B(10)**(-1130 if m==106 else -341)
