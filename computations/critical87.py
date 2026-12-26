'''Independent high-precision diagnostic, not an interval proof.
Compute the cubic using the actual two-cell stationarity map.
Compare against the branch reconstructed from the chord equations.
Also repeat the wider sign tests after deliberately damaging the tables.
'''
from decimal import Decimal as D, getcontext
import intervals87 as boxes
getcontext().prec = 92
def check(c):
    if not c:
        raise RuntimeError("inconsistent check")
def sinh(x):return (x.exp()-(-x).exp())/2
def cosh(x):return (x.exp()+(-x).exp())/2
def atanh(x):return ((1+x)/(1-x)).ln()/2
def asinh(x):return (x+(1+x*x).sqrt()).ln()
h=D('1.91')
for _ in range(10):
    h-=(h-2*sinh(h)/cosh(h))/(1-2/cosh(h)**2)
check(abs(h-2*sinh(h)/cosh(h))<D('1e-85') and 1<h<2)
e=D('1e-13')
def fixed(h):
    s=(-h).exp()
    l=1/(2*(1+s))
    return (1-(-2*h*l).exp()/(1-l*(1-s*s)))/(4*h*h)
def T(h,x):
    # Newton's method for the two stationary switch intervals near the fixed triple.
    a=4*h*h
    r=(-2*h).exp()
    l=1/(2*(1+(-h).exp()))
    def switch(x,y,t,left):
        u,v=1-a*x,r*(1-a*y)
        for _ in range(5):
            t-=(( -2*h*t).exp()-(1-t)*u-t*v)/(-2*h*(-2*h*t).exp()+u-v)
        check(abs((-2*h*t).exp()-(1-t)*u-t*v)<D('1e-83'))
        return t,-a*(r*t if left else 1-t)/(-2*h*(-2*h*t).exp()+u-v)
    y=2*fixed(h)-x
    for _ in range(6):
        g,dg=D(1),D(0)
        for start,sign in ((l,-1),(l+D('.5'),1)):
            u,du=switch(x,y,start,True)
            v,dv=switch(y,x,start,False)
            g-=sign*(u*u+2*v-v*v)
            dg-=sign*2*(u*du+(1-v)*dv)
        y-=g/dg
    check(abs(g)<D('1e-83'))
    return y
def slope(h):
    q=fixed(h)
    return ((T(h,q+e)-T(h,q-e))/(2*e))**2
k=(slope(h+e)-slope(h-e))/(2*e)
q=fixed(h)
def F(x):return T(h,T(h,x))
gamma=(2*e-F(q+e)+F(q-e))/(2*e**3)
def J(d,h):
    m,n=(1+d)/2,(1-d)/2
    t=(n*sinh(h*m)/(m*sinh(h*n))).ln()
    c=cosh(h)
    chi=atanh(d)+asinh((c*(1-d*d)*sinh(t)-d)/(1-d*d).sqrt())
    u=2*c/sinh(h)-m*cosh(h*m)/sinh(h*m)-n*cosh(h*n)/sinh(h*n)
    u+=(cosh(chi)-1)/(sinh(h)*c)
    return (chi-t)/d-h*u
def J0(h):return (cosh(h)-1)*(h*cosh(h)/sinh(h)-2)
b=-(J0(h+e)-J0(h-e))/(2*e)/((J(e,h)-J0(h))/(e*e))
u=sinh(h/2)/cosh(h/2)
B=2*(-h*u/2).exp()*sinh(h/2)*(h/u-2)/(4*h*h)
check(min(B,b,k,gamma)>0 and abs(gamma*B*B*b/(4*k)-1)<D('1e-20'))
print('PASS independent two-cell cubic vs branch, relative discrepancy below 1e-20')
print('diagnostic h, k, gamma, width constant',*(f'{v:.12f}' for v in (h,k,gamma,2/gamma.sqrt())))
for tab,center,start in [(boxes.NEG,boxes.F(1,2),-7),(boxes.POS,boxes.F(1000),-3)]:
    margins=boxes.region(center,tab,start)
    check(min(margins)>boxes.F(936313,10**12))
    for i in range(len(tab)):
        bad=tab.copy()
        bad[i]=tab[(i+1)%len(tab)]
        try:boxes.region(center,bad,start)
        except ArithmeticError:continue
        raise RuntimeError("mutant survived")
print('PASS 22 mutated rows rejected in wider NEG and POS tables')
