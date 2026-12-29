"""Uniform Cramer bounds with a free logarithmic argument. The 4001-prefix,
branch and parameter inputs are inherited. No measured trajectory is solved.
"""
from flint import arb as B,acb as C,ctx
from math import factorial
assert __debug__
ctx.prec=224
def b(t):return B(str(t))
def disk(x,z):return C(x+B(0,z.upper()),B(0,z.upper()))
d=B(4)/4002;D=b(.001548);a=disk(b(.957504),b(1.2443)*d+b(.0000001))
mu=disk(B(1),d)
c=a.tanh();p=2+c;q=2-c;r=(-4*a).exp()
f=a.sinh();g=a.cosh();s=a*g-f
U0=a*f-q*s;U1=-r*(a*f+p*s)
V0=s-q*a*f;V1=-r*(s+p*a*f)
det=2*c*s+(c*c-3)*a*f
R=b(2.01)
assert (2/(1-d))<R<B.pi()
assert d<b(.001) and 1-d/(2*(1-d))>b(.999)
assert abs(a)<1 and abs(det)>b(2.08) and abs(r*mu**2)*R.exp()<1
assert abs(p)<b(2.77) and abs(q)<b(1.28)
assert B(1).sinh()<b(1.18) and B(1).cosh()<b(1.55)
# In increasing degree of A at each total degree.
terms=[]
F=[f,s,f*a*a/2-s,g*a**3/6-(f*a*a/2-s)]
G=[g,f*a,g*a*a/2,f*a**3/6]
for k in [2,3]:
    for i in range(k+1):
        j=k-i
        v=(G[i]+c*F[i])*a**j/factorial(j)
        if j:v-=F[i]*a**(j-1)/factorial(j-1)
        h=2*F[i]*a**j/factorial(j)
        terms.append((v-h,v+h))
N=2048
for parity in range(2):
    w=b(1) if not parity else 2*R/(b(.999)*4001*D)
    worst=[B(0),B(0),B(0)]
    for i in range(N):
        # The other half of the circle follows by conjugating all three arguments.
        t=R*C(B(2*i+1,1)/(2*N)).exp_pi_i()
        y=(1-2*parity)*t.exp()
        x=mu*y
        den=abs(det*(1+y)*(1+r*mu*x))
        assert den>0
        P=p+q*x;Q=x-1
        U=U0+x*U1;V=V0+x*V1
        A=[]
        for j,(minus,plus) in enumerate(terms):
            H=minus-r*x*plus
            f1=Q if j==1 else C(0)
            A.append(w*(abs(Q*H-V*f1)+abs(U*f1-P*H))/den)
        rem=b(1.55)*(1+abs(r*x))+b(1.18)*(b(1.28)+b(2.77)*abs(r*x)+4*(1+abs(r*x)))
        prices=[max(u.upper() for u in [A[0],A[1]/2,A[2]]),
                max(u.upper() for u in [A[3],A[4]/3,A[5]/3,A[6]]),
                (w*(abs(Q)+abs(P))*rem/(24*den)).upper()]
        worst=list(map(max,worst,prices))
    print("parity",parity,"arcs",N,"degree 2,3 and remainder bounds",*(a.str(8) for a in worst))
    assert all(x<b(y) for x,y in zip(worst,[2.05,1,.7]))
# High-row induction and composition. All input radii are maxima or minima.
def H(z):return b(2.05)*z**2+z**3+b(.7)*z**4/(1-z/4)
Y=b(.199)
assert Y*b(1.24)/b(1.25)<b(.198)
assert H(Y)*(B(124)/125)**4002<b('1e-14')
assert b(4.1)*Y+3*Y*Y+b(.7)*(4*Y**3/(1-Y/4)+Y**4/(4*(1-Y/4)**2))<b(.96)
assert b(1.5608)+b(3.205)*d<b(1.565)
assert b(.5)+b(.962)*d<b(.501)
assert b(1.565)/2*(1-b(1.24)**2/(4*b(.999)))**(-b(.501))<1
print("PASS uniform chart in radius 1.24/sqrt(L) through degree L")
J=B(2450); M0=B(21000); top=B(270)
rad=b(1.239); clock=b(1.155)
qmax=b(.511)
assert qmax**2*B(1).exp()<1
# L can be increased to the floor if the scaled power is decreasing.
assert clock**2*4003/(rad**2*M0)<qmax**2
assert b(.55)*b(.31)<4 and 4003/M0<b(.31)
assert b(.55)<J/4096
for site,degree,gain,cost in [(60,18,.511,23400),(80,12,.362,24010),(100,10,.295,30010)]:
    g=b(gain)
    assert (degree+1/top)/site<b(.31)
    assert clock**2*(degree+1/top)/(rad**2*site)<g**2 and (gain==.511 or g<qmax)
    assert 300*(max(B(site),M0/top)+1/top)<cost
    assert cost*g**degree<b(.15)
    print("sites, degree, price",site,degree,(cost*g**degree).str(10))
# The moving chart still fits the old derivative tube from M0.
assert clock/(b(.02464)*M0.sqrt())<b(.325)
assert clock**2*4002/(b(1.24)**2*M0)<1
assert qmax*(1+B(1)/4002)**50<b(.60)
assert 4*Y*(b(.325)**2002+qmax**3902/b(.40))<b('1e-899')
assert 9*(M0/J)**33*b('1e-899')<b('1e-850')
# Shift, normalized residual and transfer.
h=b(.55)/(M0-b(.55));u=b(.0012)
S=(1-2*(1-u).log())/(1-2*h)
e=(h*S).exp()
assert (rad**2/4003+h)*S*e<u
assert 2*(rad**2/4003+h)*e/((1-u)*(1-2*h))<b(.0024)
assert rad/(1-u).sqrt()<b(1.24)
assert 2*(b(2.8)*Y+(1+Y)*Y)<26
assert b(1.06)**2*(1+2*Y).exp()*(b(3.8)+Y)*b(1.03)<26
assert 2*26/(1-qmax)<126
assert 9*126*2*88008*b(1.001)<b('3e8')
assert 9*126*2*b('1.5e10')*b(1.001)<b('4e13')
assert (M0/J)**33>M0**2
assert 1+100*top/(4*top-34)<27
assert 27*b('1e15')*(top+1)*(100*top/J)**33 < B(2)**270
assert b(1.004)**34<2
print("PASS derivative tube, shift, scalar transfer, series and power bounds")
# Position norm at .18/M, full prescribed predecessor, and transform.
r=b(.18)/M0
assert b(1.84)/(1-b(.18)/b(.55))<b(2.74)
assert (2*b(.295)**10)**270<b('1e-1100')
assert (2*b(.362)**12)**270<b('1e-1100')
assert (2*b(.511)**18)**270<b('1e-1100')
assert b(2.75)/(2*(1-r))<b(1.38)
assert b(.18)**2/(60*19)**2*b(2.38)<b('1e-7')
assert b('5e9')*(b(.18)/(60*19))**270<b('1e-1000')
assert (r/b(.20))**270/b(.20)<b('1e-1000')
assert 2*b(1.381)/(1-r/(1-r))<b(2.8)
assert 30010*b(.33)**12<b(.10)
assert b(.30)**270+3*271*b(.10)**270<(B(1)/3)**270
print("PASS prescribed-position substitution, scalar aliases and observations")
