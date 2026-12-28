"""Outward checks for CollarReview128.md. Run in the package root, python -B.
The chart and projected samples and their stated physical identifications are
inputs. This is a scalar check. No stationary solver or long computation.
"""
from flint import arb as B, acb as C, ctx
from math import factorial as fac
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions required")
ctx.prec = 512
pi = B.pi()
h = B("1e-6")
s = B(".135")
A = 2*pi*pi
assert 19 < A < 20
p, chart = json.loads(Path("chart125.json").read_text())
assert len(chart)==2 and len(p)==6
assert all(len(v)==16 for v in p)
d0 = [B(x) for x in p[2][:15]]
r = B(2)**-24
assert B("1.88") < d0[0] < B("1.89")
sig = sum(abs(z)*(h/r)**i for i,z in enumerate(d0[1:],1)) + 2*(100*h)**15/(1-100*h)
assert sig < 2*h
print("PASS sigma change / eta", (sig/h).str(8))

def inspect(row):
    assert len(row)==222 and all(len(v)==16 for v in row)
    coeff = [[abs(B(a)) for a in v[:15]] for v in row]
    def price(s,t,der=0,change=False):
        return sum(i**der*B(s)**(i-der)*sum(z*(t/r)**k
                      for k,z in enumerate(v) if k or i>60 or not change)
                   for i,v in enumerate(coeff) if i>=der)
    small = price(".15",h)
    mid = price(".15",B(".009"))
    large = price(".27",2*h)
    assert small < B(".32") and mid < B(".32") and large < B(".59")
    assert price(".15",h,1)<5 and price(".15",h,0,True)<B("1e-7")
    assert price(".15",h,1,True)<B("1e-6")
    assert price(".23",r)<1
    print("PASS chart .15, .15 enlarged mesh, .27", small.str(8),mid.str(8),large.str(8))
for row in chart:
    inspect(row)
# Critical-root perturbation on 5000*2^i, strips 56..87.
m=B(5000)
H=B(".011")
assert B("1.001")*h*B("1.01")*B("2.1")*m < H
assert (H+2/(B(".99")*56))/(1-H)< B(".05")
e = (B(".01")+2*h*(B(56).log()+pi)+2*H/(1-H))/56+H/(2*(1-H))
assert e < B(".0065")
assert 1/(B(".99")*56).sqrt()<s
lower=B(".9")*m-8-2*((B("4.04")*m).log()+pi)
assert (m/(B(".99")*lower)).sqrt() < B("1.1")
assert (B(113)/112)**B("1.5")<B("1.04")
# Fixed argument shifted chart and derivative of the Picard right side.
for x, hh, wmax, dermax, xmax in [
    (s,B(".0091"),".04",".07",".15"),
    (B(".25"),3*h,".08",".15",".27"),
    (B(".038"),3*h,".003",".01",".040"),
    (B(".15"),2*r,".03",".09",".155")]:
    D=(1-2*B(".9").log())/(1-2*hh)
    fac0=(hh+x*x)*(hh*D).exp()
    assert fac0*D < B(wmax)
    assert fac0*2/B(".9")/(1-2*hh) < B(dermax)
    assert x/(1-B(wmax)).sqrt()<B(xmax)
D=B("1.22")
assert (1-2*B(".9").log())/(1-4*h)<D
assert (-2*B(".9").log()+2*B("1.001")*D)<B("2.7")
assert B("1.001")*D*(B("1.001")*h*D).exp()<B("1.23")
assert B("1.001")*D*(1+B("1.23")*h)+s*s*(B("2.7")+D*B("1.23"))<B("1.31")
assert B("1.31")/B(".91")<B("1.45")
assert s*B("1.45")/(2*B(".9")**B("1.5"))<B(".2")
M0=1200*(3*h)*7+130*h
M1=1200*(3*h)*2
assert M0<B(".027") and M1<B(".008")
assert 3/(1-3*M0)<4 and (B(1)/6+3*M1)/(1-3*M0)<B(".21")
assert 4*10**7*12*B("1e-11")/(1-3*B("1e-11")) < B(".005")
assert 5*10**7*12*B("1e-11")/(1-3*B("1e-11")) < B(".007")
print("PASS time bounds, ratio, current and fast perturbations",M0.str(8),M1.str(8))
# Spatial Schwarz on the first 15 mesh slots only. Pay the rest once per site.
assert 225+2+B(224)/B("108.5")<250
space=250*56*B(56).sqrt()*2*10**5*(s/B(".25"))**222
mesh=(2*m+3)*(2*m)**B("1.5")*2*10**5*(h/B(".009"))**15
assert B("2.5")/m.sqrt() < B(".04")
end=B(".207")*(h/B(".007"))**15/(1-h/B(".007"))
edge=10**6*(2*m)**B("1.5")*end
assert edge<B("5e-47") and 8*m*end<B("1e-52")
assert space+mesh < B("1e-43")
assert 100*5*(space+mesh+2*edge)/B(".74")<B("1e-40")
assert 100*5*(B("1e-18")+space+mesh+2*edge)/B(".74")<B("1e-14")
print("PASS spatial defect, mesh defect, each frame",space.str(8),mesh.str(8),edge.str(8))
W=(B("1.1")/(B(".038")*m.sqrt()))**222
assert B(4)**(-m/20) < W and B(4)**(-m/20) < B(2)**-111
assert 4*m*(3*m)**B("1.5")*B("1e11")*W<B("1e14")*m**B("2.5")*W<B("1e-19")
assert B("2e-14")/B("8e-19") < 10**5
comp=B("1e26")*m**B("2.5")*W
harm=(56*pi).exp()*(B("1e-40")+comp*2**20/(1-B(2)**-88))
assert harm<B("1e37")
tracks=json.loads(Path("proj125.json").read_text())
assert len(tracks)==12 and all(len(t)==15 for t in tracks)
low=B(0)
for k in range(15):
    x=sum(C(B(t[k][0]),B(t[k][1]))*C(0,j*pi/6).exp() for j,t in enumerate(tracks))
    low+=(abs(x)*(68*pi).exp()/12/r**k+B("2e-11"))*h**k
assert low<1
assert 2*(20*B("1.51")+pi*B("3.01")).exp()<B("1e19")
assert (1+7*10**37)*(1+2*pi)*10**19 < 10**60
print("PASS end ratio power, harmonic price, low norm",W.str(8),harm.str(8),low.str(8))
# Through order 15 only, use the last spatial mesh slot from chart125.
eta=B("1e-5")
for row in chart:
    def jet(x,der=0,change=False):
        return sum(i**der*B(x)**(i-der)*sum(abs(B(z))*(eta/r)**k
                      for k,z in enumerate(v) if k or i>60 or not change)
                   for i,v in enumerate(row) if i>=der)
    assert jet(".2784") < B("1.02")
    assert jet(".15") < B(".32") and jet(".15",1)<5
    assert jet(".15",0,True)<B("5e-7") and jet(".15",1,True)<B("5e-6")
assert sum(abs(B(z))*(eta/r)**k for k,z in enumerate(p[2]) if k)<2*eta
assert (1+B(".75")**2)*B("1.245") < 2
# Along the alpha interpolation use the sharper actual derivative of tanh.
a0=B(".957504",".00001")
assert (abs(1-a0.tanh()**2)+2*B(".75")*2*eta)*B("1.245")<B(".6")
for u,rad,hmax,gain,center in [
       (B("2.1")*m,B(".1"),B(".12"),B(".19"),B(".074")),
       (B(100),B(".01"),B(".0011"),B(".05"),B(".001"))]:
    assert B("1.001")*eta*(1+rad)*u < hmax
    assert (hmax+2/((1-rad)*56))/(1-hmax)<gain
    assert (B(".01")+2*eta*(B(56).log()+pi)+2*hmax/(1-hmax))/56+hmax/(2*(1-hmax))<center
    assert center < rad*(1-gain)
assert (m/(B(".90")*lower)).sqrt() < B("1.2")
assert 1/(B(".90")*100).sqrt()<s
D=(1-2*B(".9").log())/(1-4*eta)
assert D<B("1.22")
assert B("1.001")*D*(B("1.001")*eta*D).exp()<B("1.23")
assert B("1.001")*D*(1+B("1.23")*eta)+s*s*(B("2.7")+D*B("1.23"))<B("1.31")
assert (B(".264")**2+2*eta)*D*(2*eta*D).exp()<B(".1")
assert (B(".264")**2+2*eta)*2*(2*eta*D).exp()/(B(".9")*(1-4*eta))<B(".16")
assert B(".264")/B(".9").sqrt()<B(".2784")
assert B("3.3").exp()*B("1.13")*2*B("5.1") < 1000
P0=1200*B("1.3")*eta*7+130*B("5e-6")
P1=1200*B("1.3")*eta*2
assert 3/(1-3*P0)<5 and (B(1)/6+3*P1)/(1-3*P0)<B(".40")
assert 1/(1-s/B(".264"))<3
f0=250*56*B(56).sqrt()*3000*(s/B(".264"))**222
assert f0<B("7e-57") and 100*6*f0/B(".48")<B("1e-53")
end0=3000*(B("1.2")/(m.sqrt()*B(".264")))**222
assert end0<B("1e-250") and B(2)**(-m/10+4)<B("1e-140")
assert B("1e26")*m**B("2.5")*B("1e-135")<B("1e-99")
harm15=(56*pi).exp()*(B("1e-53")+B("1e-99")*2**15/(1-B(2)**-82))/eta**15
assert harm15<B("3e98")
low15=B(0)
for k in range(15):
    x=sum(C(B(t[k][0]),B(t[k][1]))*C(0,j*pi/6).exp() for j,t in enumerate(tracks))
    low15+=(abs(x)*(68*pi).exp()/12/r**k+B("2e-11"))*eta**k
assert low15<1
assert (20*B("1.39")).exp()/2 < B("1e12")
assert (1+2*pi)*B("1e12")*harm15 + B("1e20")*eta**-15 < B("1e113")
print("PASS quotient at order 15, weighted defect and unweighted harmonic",f0.str(8),harm15.str(8))
# Sharper long chart and earlier bridge. All positivity checks use the same
# external low-order physical boxes as the manuscript.
a=C(B(".957504",".001"),B(0,".001"))
chi=a.tanh()
assert abs(chi)<B(".75") and abs(chi-B(".74")) < B(".02")
assert abs(a)<1 and abs((-4*a).exp())<B(".03")
d=2*chi*(a*a.cosh()-a.sinh())+(chi*chi-3)*a*a.sinh()
assert abs(d)>1
assert 1-B(".03")*B(".051").exp()>B(".9")
assert B(".05")*641/642-(B(".05").exp()-1-B(".05"))>B(".04")
assert B("1.5").exp()<B("4.5")
raw=B("4.5")+B("1.6")*6+B(".03")*(B("4.5")+3*6)
assert raw<32
assert 2*B(".03")*(B("5")+3*(B("5")+B("6"))+6)<32
D=B("2e11")
assert B(".207")/B(".04")<6
assert (B(".1")/642+B(".0001")/642)*B("1.001")*2/B(".9")/(1-2*B(".1")/642)<B(".001")
assert B(".051").exp()<2
v=200/D
cost=32*10**5*(2*v*v/(1-v)+32*768/(D-768))
assert cost<B(".394")
M=B(10**7)*B(2)**102
assert (8*D*10**5)**2*1004 < M < B("1e38")
assert 200*D**641*B(fac(642)).sqrt()*(3/M.sqrt())**642*M**3 < B("1e-3000")
assert 100*(2*D*(1002/M).sqrt())**642 < B("1e-3500")
assert 2*10**5*(2/(B(".038")*B("1e7").sqrt()))**642 < B("1e-1100")
assert B("1e35")*B("1e7")**B("2.5")*B("1e-1100")*2**239*2 < B("1e-975")
assert B("1e35")*M**3 * B("1e-3500") < B("1e-3350")
assert B("1e35")*M**3 * B("1e-4000") < B("1e-3850")
assert 239**239 < 10**570
print("PASS raw long chart, inductive ratio, bridge length",raw.str(8),cost.str(8),M.str(8))
# Broader analytic collar. Previous constants c,r,p,alpha unchanged.
c=B(2)**-12
p=B(2)**-24
r=B(2)**-18
fa=B(2)**-56
fy=B(2)**-75
d=B(2)**-82
delta=d*d/8
tau=2*A*d
assert B(2)**-55-2*B(2)**-100 > fa
assert B(2)**-73-2*B(2)**-100 > B(2)**-74
for rate in (B(2)**-74,A*p/2,c/4-A*p):
    assert rate-2*B(2)**-100 > fy
assert tau<fy/2 and tau<fa*r/6 and tau<c/2-A*p
assert 2**13*2*A*delta < fa/2
assert (1+delta)**2+1-d*d < 2*(1-d*d/4)
assert B(2)**177*delta/4==256
print("PASS analytic rate, physical rate, endpoint tau",fa.str(8),fy.str(8),tau.str(8))
# Use the exact finite sum and bound the infinite tail by the first
# omitted term a second time. No products of floating point scalars.
T=B(10)
def coeff(j):
    price = 2*20**j/B(fac(j-1))
    if j==15:
        return price*T**113
    if j<=20:
        return price*T**(60+6*j)
    if j<=29:
        return price*T**(98+13*j)
    if j<=239:
        return price*(T**(301+13*j)+T**(-2900+45*j))
    return T**(350+46*j)
def price(h, base, order):
    value=B(0)
    for j in range(15,241):
        val=coeff(j)
        if base==12:
            val*=B(fac(j-1))/fac(j-12)/T**33
        value+=val*h**(j-base-order)*fac(j-base)/fac(j-base-order)*(1+(j==240))
    return value
assert 9*10**9*fac(246)>10**33*fac(236)
for n,limits in ((235,("1e-161","2e-90","3e-19","7e-114","1.1e-42")),
                 (167,("7e-80","5e-29","3e22","2e-52",".094"))):
    x=B(2)**-n
    assert 5*T**46*x < B(".5")
    for (base,order),lim in zip([(11,0),(11,1),(11,2),(12,0),(12,1)],limits):
        t=price(x,base,order)
        print("collar 2^-%d"%n,("q" if base==11 else "W"),"derivative",order,t.str(9))
        assert t<B(lim)
# Original 265 price under the published cutoff and a fallback that drops
# only the extra spatial slot in the improved argument.
original = B(0)
u=B(2)**-235
for j in range(15,221):
    if j<=29:
        pricej=2*20**j*T**(98+13*j)/fac(j-1)
    elif j<=219:
        pricej=2*20**j*(T**(301+13*j)+T**(-2900+62*j))/fac(j-1)
    else:
        pricej=2*T**(350+63*j)
    original+=pricej*u**(j-11)
assert 5*T**63*u < B(".5") and original < B("8.09e18")
fallback=price(delta,11,0)+2*20**15*T**150*delta**4/fac(14)
assert fallback<B("7e-43")
print("PASS original remainder and wider fallback without slot 15",original.str(9),fallback.str(9))
print("PASS cubic q and quadratic W remainders and derivatives, both parities")
