"""Scalar audit of Theorems 275-279, conditional on the recorded inputs.
Run python -B pricetest129.py with python-flint 0.9.0 in the edition directory.
No trajectory reconstruction. Two symbolic truncations use inequalities only.
"""
import hashlib, json, re
from math import factorial, comb, perm
from pathlib import Path
from flint import ctx, arb as R, acb as C, acb_series as S, arb_mat as Mat
if not __debug__: raise RuntimeError("Assertions required")
ctx.prec=900
ctx.cap=12
def read(name,digest):
    raw=Path(name).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==digest
    return raw.decode()
chart,_=json.loads(read("chart125.json","5fb4ce7a41c51b1d33d0d98567456519b04775eb497e59cf111b814a1cdc554f"))
proj=json.loads(read("proj125.json","bb55d405f88d1a6c701885bdc10728e9890849a33bf210a81b4ac137bca02466"))
r=R(2)**-24
s=R(2)**-236
pi=R.pi()
ip=C(0,pi)
D=2*pi*pi
tau=R("1e-11")*r**14
q=(R("5.5")/R(5000).sqrt())**222
gain=(68*pi).exp()
err=(10**26*5000**2*R(5000).sqrt()*q*2**14/(1-R(2)**R("-94.5"))
     +(-156*pi).exp()/(1-(-144*pi).exp())+(-209*pi).exp()/(1-(-228*pi).exp())
     +4*R("1e-216")+2600*R(2600).sqrt()*R("1e-219"))
assert gain*err<tau and len(proj)==12
# Use truncated complex power-series arithmetic.
harm=[]
for i in range(11):
    u=sum(C(*map(R,row[i]))*(ip*j/6).exp() for j,row in enumerate(proj))*gain/12
    harm.append((u+C(R(0,tau),R(0,tau)))/r**i)
H=S([R(1)/(j+1) for j in range(12)])
u=S((1-1/H).coeffs()[1:])
assert all(u[i].real.contains(R(1)/j) for i,j in enumerate([2,12,24]))
sig=S([R(v)/r**j for j,v in enumerate(chart[2][:11])])
Y=S([(R(v)+R(0,"1e-95"))/r**j for j,v in enumerate(chart[5][:11])])
L=H*S([z.conjugate() for z in harm])*((sig-u)*D).exp()*((Y*ip).exp()+S(harm)*ip)/2
P=-H*S(harm)*(u*D-Y*ip).exp()/2
def amp(j,e):return -(-1)**j*L[j].imag-(-1)**e*P[j].imag
b=amp(0,1)/pi
coeff=[[amp(j,e)*D**j/(pi*b) for j in range(11)] for e in [0,1]]
A,B=coeff[1][1:3]
k=11292565130734167556778052681891166502
kap=(2*A/s).sqrt()+B/A-2*A/3
assert R(".12179")<kap-k+1<R(".12180")
assert 4503063779<b<4503063781 and coeff[0][0]>1+R("1e-7")
assert all(min(col)>0 and col[1]>R("577.3") for col in coeff)
def base(m):
    z=R(0)
    for j in range(10,0,-1):
        z=(z+coeff[m%2][j])/(m-j+1)
    return coeff[m%2][0]+z
g=R(".202895118378028313")
def debit(m):
    return R(".0485")*(D/g)**(m+1)/(g*b*factorial(m)*(m+2)*R(m+2).sqrt())
def reserve(m):
    return base(m)-debit(m) if m<800 else base(m)+R(0,"1e-380")
assert D/g<100 and 800*debit(800)*(801*s).exp()<R("1e-380")
assert all(reserve(j)>2 for j in range(249,800))
assert max(base(249),base(250))<24
assert (k*s).exp()*R("6.327e28")*(2*s)**12/(132*b*s)<R("1e-740")
# Adjacent gaps need only the first two nonconstant numerators.
def gamma(i): return (i*s).expm1()/(i*s)
excess=gamma(k)*(1+A/(k-1))-1+R(0,"1e-67")
assert 24*(R(249)/(k-10))**2*gamma(k)<R("1e-67")
assert R("1.02261845800677439178")<excess*10**34<R("1.02261845800677439179")
assert 2*(s+R(10)/(k-12))*24*(R(249)/(k-12))**3*gamma(k+2)<R("1e-135")
for i,L0 in [(k-2,"1.79916"),(k+2,"1.40849")]:
    gap=sum(a*(gamma(i)/perm(i-1,j)-gamma(k)/perm(k-1,j)) for j,a in enumerate([1,A,B]))
    gap+=R(0,"2e-135")
    assert gap>R(L0)*R("1e-108")
    print("PASS 275 gap",i-k,gap.str(13))
print("PASS 275 excess",excess.str(25))
L=R(2).log()
I=R(0)
for j in range(12):
    if j:L=R(1)/j-L
    I+=2*(-1)**j*comb(11,j)*factorial(j)*factorial(11)*L/factorial(12+j)
l=R("6.3262e28")/(11*b)
u=R("6.3266e28")*(11*s).exp()/(11*b)
Nlo=I*s**21*l**2*(-502*s).exp()
Nhi=I*s**21*u**2*(4*s).exp()
assert R("1.7407e-1457")<Nlo<Nhi<R("1.7410e-1457")
print("PASS 276",I.str(13),Nlo.str(13),Nhi.str(13))
# Use printed transfer intervals as conditional inputs.
def charge(m,X):
    return X*226*227/(m*(m-1))-reserve(m)
table=read("samplecheck127.log","2a40304c1a4bb246b65e1bee1194aa146d133a26d94d52efbc91926fd6b5e17d").splitlines()
raw=[]
for j,p in enumerate(["8.27e1122","1.031e1127","1.281e1131"]):
    row=next(row for row in table if row.startswith(str(251+j)+" X "))
    x,f=map(R,re.findall(r"\[[^]]+\]",row)[:2])
    val=charge(249+j,x+R(0,(f+R(p)*R("6.33e-1137")).upper()))
    assert R([".664222",".631412",".569451"][j])<val<R([".664224",".631606",".631669"][j])
    raw.append(val)
assert sum((x.lower()-R("1e-740"))**2 for x in raw)>R("1.1641")
assert sum((x.lower()*250/(250+j)-R("1e-600"))**2 for j,x in enumerate(raw))>R("1.15585")
assert sum((charge(249+j,R(x))-R("1e-740"))**2 for j,x in enumerate(["28.54","28.28","27.98"]))>R("1.14")
assert 2*R(".16788")+raw[0]<1
log=read("transfer128.log","fee53cbf0dddc2e71049bfae7e0de30aa08ef2a59fb4b8151e5f3bac22c5c7a3").splitlines()
head,model=[],[]
for j in range(10):
    i=j+250
    line=next(line for line in log if line.startswith("conditional "+str(251+j)+" center "))
    x,f=map(R,re.findall(r"\[[^]]+\]",line)[:2])
    amp=(D/R('6381510e-12'))**i/(factorial(i-3)*226*227*R("4503063779"))
    w=charge(249+j,x+R(0,(f+amp*R("4.05e-1163")).upper()))
    head.append(gamma(i)*w+R(0,"1e-740"))
    model.append(head[-1]-gamma(i)*R(".7354")*R(".95")**(j+2))
tot=sum(x*x for x in head)
err=sum(y*y for y in model)
print("277 squared charges from center intervals",tot.str(10),err.str(10))
assert R("2.925")<tot<R("2.935") and err<R(".000265")
# 278. Verify both contact systems, dual signs and noncontact margins.
ctx.prec=240
cap=[reserve(i) for i in range(249,28002)]
def contacts(J,indices,vals,opt):
    q=1-1/cap[J-249]
    center=list(map(R,vals))
    X=[z+R(0,"1e-22") for z in center]
    def data(vec):
        p,h,g,W=vec
        jac,rem=[],[]
        for j,i in enumerate(indices):
            n=i-J
            c=cap[i-249]
            a,v=(-h*n).exp(),(-g*n).exp()
            jac.append([c*(a-v),c*n*(q-p)*a,c*n*p*v,-1+j%2])
            rem.append([c*(1-(q-p)*a-p*v)-(1 if j%2 else W)])
        return Mat(jac),Mat(rem)
    J0,f0=data(center)
    err=J0.solve(f0)
    U=J0.solve(data(X)[0])
    assert max(abs(err[i,0]) for i in range(4))<R("1e-24")
    assert max(sum(abs(U[i,j]-int(i==j)) for j in range(4)) for i in range(4))<R("1e-14")
    p,h,g,W=X
    assert 0<p<q<1 and 0<g<h and abs(W-R(opt))<R("1e-10")
    # Solve H=H'=0 for signed coefficients, then inspect signs.
    rows=[]
    for step in [h,g]:
        row=[(-step*(i-J)).exp() for i in indices]
        rows.extend([row,[v*(i-J) for i,v in zip(indices,row)]])
    c=Mat(rows).solve(Mat([[-1],[0],[-1],[0]]))
    assert min(c[i,0]*(-1)**(i+1) for i in range(4))>R(".0014")
    v,w=q-p,p
    a,b0=(-h).exp(),(-g).exp()
    for i in range(J,28000):
        if i!=J and i not in indices:assert 1<cap[i-249]*(1-v-w)<W
        v,w=v*a,w*b0
    assert (28000+577)*(v+w)<577 and g.exp()>1+1/R(28577)
    assert max(base(28000),base(28001))<R("1.03")<W
    print("PASS 278 minimax",J,W.str(13))
contacts(249,[295,605,2344,23483],
     [".0649085608764766480299407",".0011411718538348569152413",
      ".0000421848935443682898080","1.1069342820974157120124031"],"1.1069342821")
contacts(253,[299,607,2264,18387],
     [".0822085484602008356138218",".0011701649341847563031827",
      ".0000537321737356874424685","1.0969509851283957779093454"],"1.0969509851")
q0,p0,h0,g0=map(R,[".95662522",".06490856",".001141172",".00004218490"])
v,w=q0-p0,p0
T=1-1/cap[0]
h=(T/(1-1/cap[331])).log()/331
fee=R(0)
for i in range(249,28000):
    c=cap[i-249]
    assert 1<c*(1-v-w)<R("1.106935")
    if i<252:fee+=((1-v-w)*raw[i-249].upper())**2
    if i not in [249,580]:assert c*(1-T*(-h*(i-249)).exp())>1
    v,w=v*(-h0).exp(),w*(-g0).exp()
assert fee<R(".00244") and g0.exp()>1+1/R(28577)
assert h>g0 and 28577*max(v+w,T*(-h*(28000-249)).exp())<577
print("PASS 278 rounded and single node choices")
orig=[charge(249+j,R(x).union(R(y))) for j,(x,y) in enumerate(
    [("28.5505749","28.5505750"),("28.2840336","28.2840338"),
     ("28.0245262","28.0245263"),("27.7718194","27.7718196"),("27.525","27.526")])]
def margin(data,peak,floor):
    n=len(data)
    def row(i,j):
        if min(i,j)<0:return R(0)
        h=abs(i-j)
        return (data[h]+R(0,"1e-28"))*500/(500-h)-peak-(floor if h==0 else 0)
    d=R(".95")
    def m(i,j):return row(i,j)-d*(row(i-1,j)+row(i,j-1))+d*d*row(i-1,j-1)
    vals=[m(i,i)-sum(abs(m(i,j)) for j in range(n) if i!=j) for i in range(n)]
    return min(v.lower() for v in vals)
a=R(".6642204").union(R(".6642250"))
t=R(".7527").union(R(".7528"))
price=1+excess
assert price>2*a*R(".7527")+R("1e-6") and price<2*a*R(".7528")-R("1e-6")
assert R(".6642204")<orig[0]<R(".6642250")
assert R(".6642204")<head[0]<R(".6642250")
assert R("1.040601")<R(".6642204")+1/(4*R(".6642204"))-R("1e-740")
assert R("1.040604")>R(".6642250")+price*price/(4*R(".6642250"))
d=k-250
L,U=R(".7527"),R(".7528")
lower=L*(1+L)*l*s**11/12*(1-U)*(-d*s).exp()/(1-U*(-d*s).exp())
upper=U*(1+U)*u*s**11/12
assert R("4.7154e-765")<lower<upper<R("4.7167e-765")
for data in [orig,head]:
    assert margin(data,0,0)>R(".05")
    bound=margin(data,R(".35"),R(".0103"))
    assert bound>R(".002") and data[4]<R(".545")
    print("PASS 279 low degree extension",len(data),bound.str(8))
print("PASS 279 correction",lower.str(8),upper.str(8))
# Symbolic upper truncation uses one Fejer spike and a uniform floor.
assert u/l<1+R(".000064")
H=R("1e693")
assert 2*(1+H)*u*s**10/(1-U)**2<156
assert 156*R(".000064")<R(".0100")
assert R(".35")*500*(1-R(".25")**2/6)**2>160
assert u*s**11/(12*(1-U)**2)<R("1e-760")
# Symbolic lower truncation uses the Poisson kernel and a short Toeplitz test.
assert 1+64*d*s/10**6<R("1.00001")
m=sum((j+1)*L**j for j in range(65))
assert m*l*s**10*(1-R("2e-5"))**11*(1-R(-20).exp())/R("1.00001")>R("7.7e-692")
assert (10**6/s+1).log()+1+R(100).log()<200
assert 2*R("7.7e-692")*(2*H-200)>307
assert 10**6*R(".665")/10**10<R(".0001")
assert 252*(R(".665")+R(".0001")+R(".546"))<306
assert (1-U)**2>R(".06")
print("PASS folded gap scalars")
# Physical derivative readings differ from secants by less than 10^-28 here.
assert all(abs(y)<1 for y in head) and gamma(259)-1<R("1e-28")/2
values=[x+R(0,"1e-28") for x in head]
r0=R(".95")
assert min(values)>R(".42")
errs=[x-r0**j*values[0] for j,x in enumerate(values[1:],1)]
inc=[v-r0*w for w,v in zip(values,values[1:])]
assert sum(x.abs_upper()**2 for x in errs)<R(".000180")
assert sum(x.abs_upper()**2 for x in inc)<R(".0000172")
assert 2*R(".000180")<R(".019")**2
assert 974828+172==975000
print("PASS derivative model and adjacent differences on the measured head")
