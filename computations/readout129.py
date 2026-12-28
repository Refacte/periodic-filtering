"""Direct dyadic readout with a split alias bound, two independent radii.
No minus-counterterm reconstruction. Does not generate new trajectories."""
from flint import arb as B,acb as C,ctx
from math import factorial
from evidence129 import P,audit,price,Q,sys
assert __debug__ and len(sys.argv)<=2
data=audit(P(sys.argv[1] if len(sys.argv)>1 else 'circle129'),mutate=False)
N=429
charges=[price(row) for row in data.values()]
q=(2*sum(charges)-charges[0])/N
ctx.dps=1460
def convert(x):return B(x.numerator)/x.denominator
mean=convert(q)
r=B('6381510e-12')
J,M=2450,21000
H=[]
for i,(_,_,_,h,(x,y)) in data.items():
    w=C(B(2*i)/N).exp_pi_i()
    z=w*r
    u=C(convert(x),convert(y))
    assert u.is_exact() and ((i==0)==(u.imag==0))
    H.append((w.conjugate(),-u*(1-z).log()/(2*z)))
poly=B(4096)**62*r**N/(1-r**N)
assert poly<B('1e-2004')
A=2*B.pi()**2
d=B('4503063780.4878928094','1e-8')
X={}
def fixed(k,fac):
    assert k<=272 and 320-k-33>=15 and (320-k-33)*(J-10)>10*J and k+1<312
    assert 2*(k+1)*B('1.5e10')/B('.81')<B('1.02e13')
    eta=(B(M)/J)**(k+5)*2*M*(B('1.155')/(B('.02678')*B(M).sqrt()))**2002
    assert 9*eta<B('1e-56') and 18*eta*B('1.02e13')<B('1e-600')
    def alias(g,cap):
        return B(cap)/(B(g)**k*((B(g)/(4096*r))**N-1))
    return tuple(fac*4096**k*t for t in (eta*18*88008/B('.81'),alias('1.17','1e-54'),alias('1.033','1e-112')))
print('mean bound',mean.str(10))
for n in range(229,274):
    k=n-1
    h0=(H[0][1].real+2*sum((a**k*x).real for a,x in H[1:]))/N
    lo=B('.15060864')/(n*B(n).sqrt()*B('.20290')**n)
    hi=B('.15443108733')/(n*B(n).sqrt()*B('.202895118378028313')**n)
    fac=A**k/(factorial(k-3)*226*227*d)
    center=fac*(lo.union(hi)+(-1)**k*h0/r**k+B(0,poly))
    amp=fac/r**k
    c,l,j=fixed(k,fac)
    fee=c+l+j+amp*mean
    X[n]=center+B(0,fee)
    print(n,'center, remote, auxiliary alias, difference alias, measured, lower, upper',center.str(12),*[v.str(7) for v in [c,l,j,amp*mean]],X[n].lower().str(12),X[n].upper().str(12))
    if n==229:assert X[n]<B('-4.30')
    elif n==230:assert X[n]>B('16.88')
    elif n<=261:assert X[n]>B('24.52')
    elif n<=271:assert X[n]>20
    elif n==272:assert X[n]>0
    else:assert X[n].contains(0)
print("PASS finite signed comparison 229 and 230..272")

# Measured angular head. Use the rational reserve with the entire term moved.
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import adverse126 as cut
ctx.dps=110
for p in (249,250):
    prev=None
    cost=B(0);sq=B(0)
    for m in range(p,270,2):
        k=m+1
        reserve=1+(2*cut.K/cut.b if m%2==0 else 0)+sum(c[m%2]/cut.perm(m,j) for j,c in enumerate(cut.co,1))
        y=226*227*X[m+2]/(m*(m-1))-reserve
        # q<7e28, b>4.5e9, delta=2^-159.
        jump=k*B("7e28")*B(2)**(-159*12)/(132*B('4.5e9'))
        assert jump<B('1e-545')
        assert y>B('.01')
        w=y+B(0,jump)
        if prev is not None:
            rr=B(m-20)/(m+4)
            a=w-rr*prev
            debt=max(B(0),(-a).upper())**2/(1-rr**2)
            cost+=debt
            sq+=abs(a)**2/(1-rr**2)
        print('angular',m,'y',y.str(8),'cumulative adverse upper',cost.upper().str(7))
        prev=w
    print('parity starting',p,'adverse upper',cost.upper().str(9),'square upper',sq.upper().str(9))
    assert cost<B('.01') and sq<B('.01')
print('PASS observed angular differences through m=269 only')

# Different Fourier path: transform raw ordinates on the full grid.
# Apply h(z)/(2z) by a cyclic convolution, no logarithms in this route.
from evidence129 import pair,positions
ctx.dps=1480
def raw_transform(xy):
    t=[C(convert(x),convert(y)) for x,y in xy]
    values=t+[v.conjugate() for v in reversed(t[1:])]
    assert len(values)==429 and all(v.is_exact() for v in values)
    hat=C.dft(values)
    assert all(a.imag.contains(0) for a in hat)
    width=max(abs(z).upper() for z in values)*r**260/(2*(1-r))
    assert width<B('1e-1330')
    weights=[r**l/(2*l+2) for l in range(260)]
    def read(k):
        return B(0,width)+sum(hat[(k-l)%N].real*u for l,u in enumerate(weights))/N
    return read

new=raw_transform([v[-1] for v in data.values()])
old=raw_transform([pair(i,row) for i,row in enumerate(positions)])
for k in range(228,273):
    h0=(H[0][1].real+2*sum((a**k*x).real for a,x in H[1:]))/N
    assert new(k).overlaps(h0) and abs(new(k)-h0)<B('1e-1325')
print('PASS raw DFT with 260-term cyclic convolution vs all 45 logarithmic transforms')
k=261
n=k+1
eta=A**k/(factorial(k-3)*226*227*d)
lo=B('.15060864')/(n*B(n).sqrt()*B('.20290')**n)
hi=B('.15443108733')/(n*B(n).sqrt()*B('.202895118378028313')**n)
shift=sum((1 if i==0 else 2)*convert(v[3]).sqrt() for i,v in data.items())/N
assert abs(old(k)-new(k))<B('.501')*shift
ret=old(k)*(-1)**k
amp=eta/r**k
priceback=amp*(mean+B('.501')*shift)
Y=eta*(lo.union(hi)+ret/r**k+B(0,poly))+B(0,priceback+sum(fixed(k,eta)))
assert Y>0 and Y.overlaps(X[262])
print('old centers order 262, movement mean, return price, lower',shift.str(9),priceback.str(9),Y.lower().str(10))
print('PASS old-center target 262 independently of the new Fourier positions')
