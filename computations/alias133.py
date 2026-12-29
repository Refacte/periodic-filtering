"""Improved three terminal problems, alias only. Run in the supplement root with
python -B alias133.py and assertions enabled. Uses python-flint and the pinned
derivative tests. No input from a trajectory run, timing or estimated sign.
"""
from hashlib import sha256
from pathlib import Path
import io,contextlib
if not __debug__:
    raise RuntimeError("enable assertions")
source=Path('reachcheck124.py').read_bytes()
assert sha256(source).hexdigest()=='6db20a0567d4a441271247e98d186bdd4ef6381e46d9aeb8420a756152d07813'
pre=source.decode().split('def check(g,old):')[0]
assert pre.count('.00034')==2
with contextlib.redirect_stdout(io.StringIO()):
    # Repeat all six derivative tests at the larger rate increment.
    exec(pre.replace('.00034','.00037'))
assert (J,M,r)==(2450,21000,B(1)/4096)
N=18000
large,mid,small=map(B,('1.67','1.22','.977'))
def out(name,*args):
    print(name,*[t.str(10) for t in args])

def clocks(g,end,den):
    x=g*r
    h=x/(1-x)
    t,u=time(x,end,B('1.89'))
    assert terms(d[2],x)+tail(x)<B('1.89')
    assert B(d[2][0])>B('1.88') and terms(d[2],x,1)+tail(x)<B('.001')
    assert u<32 and t<2*B.pi()
    # Use the two arcs with the actual |hv|, and bound |v| initially by j-32 below.
    if end==J:
        assert t<B.pi() and den==1
    elif end==N:
        assert B.pi()<t and -t.sin()>den
    else:
        assert end==M and t>B.pi()
        # For the second arc, split by |Re(hv)| into bins of length .05.
        assert t*t-4<(3*B.pi()/2)**2
        for k in range(40):
            xlo=B(k)/20
            b0=(-(xlo+B('.05'))).exp()
            c0=(t*t-xlo*xlo).sqrt().cos()
            assert 0<den<1
            if b0>c0:
                assert 1+b0*b0-2*b0*c0>den**2
            else:
                assert 1-c0*c0>den**2
    def limit(j):
        return max(h/(1-(-h*j).exp()),h/den)
    assert 2*limit(J-32)<B('.0015')
    # The logarithm after removing log(j).
    def low(j):
        _,v=time(x,j,B('1.89'))
        cost=(v-3)/B('1.89')-B(j).log()
        return B('1.88')*B(J).log()-B('.001')*B(M).log()-B('1.89')*cost-3
    assert low(end)>0
    if end==N: assert low(3000)>10
    return limit
biglim=clocks(large,J,B(1))
mlim=clocks(mid,N,B('.78'))
slim=clocks(small,M,B('.988'))
out('radius check',biglim(J).sqrt())
assert biglim(J)<B('.02546')**2
assert mlim(J+10)<B('.02395')**2 and mlim(3000)<B('.0226')**2
assert slim(J)<B('.0236')**2 and slim(N)<B('.015554')**2
out("spatial J big, J mid, N small",biglim(J).sqrt(),mlim(J+10).sqrt(),slim(N).sqrt())

# Shift on the larger mesh disk. Only 12/J^2 becomes 13/J^2.
sstar=B('.02397')
xx=mid*r
a0=B('2.16')/J
u=xx/(1-xx)
dl=(1-2*(1-a0).log())/(1-2*u)
vl=dl*(dl*u).exp()
gain=B('4.34')/J
assert (sstar**2+u)*vl<a0
assert (sstar**2+u)*2*(dl*u).exp()/(1-a0)/(1-2*u)<gain
assert sstar/(1-a0).sqrt()<B('.024')
assert (vl+4*sstar*sstar)/(1-xx)/(1-gain)<B('1.02')
assert 4*sstar*sstar*a0/(1-a0)/(1-gain)<13/B(J)**2
assert B('.5')/(1-a0)**B('1.5')<B('.51')
assert B('.51')*sstar*B('1.02')<B('.013') and B('.51')*sstar*13/J<B('.0001')
assert 1+B('2.4')*sstar**2<B('1.002')
assert (B('.0398')**2+u)*B('1.03')<B('.005') and B('.0398')/B('.995').sqrt()<B('.04')
dc=(1-2*B('.99').log())/(1-2*u)
assert dc*(u*dc).exp()<B('1.03')
assert 2*(u*dc).exp()/(B('.99')*(1-2*u))<B('2.1')
assert (B('.0398')**2+u)*B('2.1')<B('.004')
assert 1/(B('.9575')-B('.00037'))<B('1.06')
assert B('1.44').exp()<5 and (-4*(B('.9575')-B('.00037'))).exp()<B('.03')
assert B('1.06')**2*5*(1+2+B('.8')+B('.22'))*(1+B('.03'))<100
assert 2*((2+B('.8'))*B('.22')+B('1.22')*B('.22'))<100
assert B('.22')*B('.6')**270+B('.024')**61/B('.23')**61<B('1e-40')/J
assert B('.207')/(1-large*r/B('.007'))<B('.221')
assert B('.185')/(1-large*r/B('.006'))<B('.199')
assert B('.03630')/B('.995').sqrt()<B('.0364')
assert B('.185')/(1-mid*r/B('.006'))<B('.20')
assert 6*B('.20')*(B('.024')/B('.0364'))**642<B('1e-116')
def step(g,da):
    x=g*r
    assert terms(d[0],x,1)+tail(x)<da
    z=x/B('.007')
    ct=B('.207')*z**63/(1-z)
    for row in rows:
        assert sum(terms(v,x,1)*B('.024')**i for i,v in enumerate(row))+ct<B('.02')*x
    return transfer(x,da)
sfee=step(small,B('.00031'))
mfee=step(mid,B('.00037'))
print("PASS shifts, chart and derivative boxes")
# Comparison at the intermediate radius with a separate price per site.
def levels(grid,lim,fee):
    prod,inj=B(1),B(0)
    for j,k in zip(grid,grid[1:]):
        v=lim(j)
        assert v<sstar**2
        prod*=(1+B('2.4')*v+fee)**(k-j)
        inj+=prod*(k-j)*(v.sqrt()/B('.03630'))**871
    return prod,inj
gm,im=levels([J,2460,2470,2500,2550,2700,3000,N],lambda j:mlim(j+10 if j<3000 else j),mfee)
assert gm<B('1e14')
# Scalar independent spatial maximum 100, no coefficient summation needed.
hm=3*2*100*im
midprice=88008*3*hm
out("mid product, physical at J, projected",gm,hm,midprice)
assert hm<B('1e-108')
assert midprice<B('1e-115')

# On the smallest disk charge residuals only on [N,M). The shifted endpoint
# need not be bounded by .015554, since the residual uses the current input.
gs,_=levels([J,3000,4000,5000,6000,7000,8000,9000,10000,12000,14000,16000,N,M],slim,sfee)
assert gs<B('2e9')
x=small*r
assert B('.216')/(1-x/B('.0028'))<B('.237') and B('.185')/(1-x/B('.006'))<B('.194')
w=B('.015554')
ds=9*gs*(B('.95')*(w/B('.0305'))**871+2*(M-N)*200000*(w/B('.03630'))**871)
shortprice=ds*88008
out("small product, converted difference, projected",gs,ds,shortprice)
assert shortprice<B('1e-185')
# Two stationary solves. The larger disk uses no regular upper trajectory.
# Reference Jacobian at twice the mesh radius. Only the high product tail
# uses this first derivative. The nonlinear state ball retains the old bound.
assert 3000*3*2*6*B('3.2').exp()*B('1.03')<B('1e7')
assert (18+B('5.2'))/B('1.6')<15
assert (B('3.9')+B('5.2')+1)*16*7*B('6.3').exp()<B('1e7')
assert 1+3*1000<10**7
assert 3000*3*2*(B('2.8')+B('1.1')+B('2.1'))<B('1e7')
def stationary(g,sj,H,deficit,correction):
    x=g*r
    assert terms(d[0],x,1)+tail(x)<B('.00052')
    z=x/B('.007')
    rate=10**6*tail(x)/(B('.001')-tail(x))
    cj=3*(H+B('.221')*(sj/B('.04'))**270+B('.199')*(sj/B('.0364'))**642+B('.207')*z**63/(1-z))
    # Common reference inverse (Sections 639--641)
    v=(g/2)**230 # Schwarz after subtracting the retained product
    L=B('1.4e10')
    assert 1/(2*(1-x))<B('.501')
    defect=L*(B('1e-76')+v*(10**7+1)+max(rate,cj)*1000+B('1.6e-20'))
    out('defect',defect)
    assert defect<deficit
    assert L/(1-deficit)<B('1.7e10')
    h=B('.501')*L*v/(1-g/2)
    assert h+(B('77088004.008')+h)*deficit/(1-deficit)<correction
    assert B('1.7e10')*B('1.6e-20')<B('1e-9')
    ordtail=3000*(B('3.5e-48')*3000*(g/2)**230+1000*(g/4)**230/(1-g/4))
    t=g.log()/B(2).log()
    def interpolate(p,q):return B(p)**(1-t)*B(q)**t
    o=interpolate('1.8e-67','1.2e-49')+ordtail+rate
    term=interpolate('4e-66','3.5e-48')+10*(g/3)**230/(1-g/3)+cj
    fold=B('4e-80')+10**6*(g/4)**230/(1-g/4)+rate
    mx=max(o,term,fold)
    assert mx*B('1.7e10')<B('1e-37')
    cap=77000000*o+88000*term+B('4.008')*fold+correction*mx
    out("radius, change, defect, ordinary, terminal, fold, projected",g,cj,defect,o,term,fold,cap)
    return cap
assert stationary(mid,B('.02395'),hm,B('1e-9'),8)<B('3e-54')
bigprice=stationary(large,B('.02546'),B(0),B('.15'),14000000)
assert bigprice<B('1.4e-45')

# Round caps before computing the alias price.
mags=tuple(map(B,('1.4e-45','2e-148','2e-240')))
assert all(q<c for q,c in zip((bigprice,midprice,shortprice),mags))
b=B('4503063780.4878928094','1e-8')
a=4096*B('5900000e-12')
for k in range(228,324):
    W=(2*B.pi()**2*4096)**k/(factorial(k-3)*226*227*b)
    fees=[W*c/(g**k*((g/a)**429-1)) for g,c in zip((large,mid,small),mags)]
    total=sum(fees)
    if k<=321:assert total<B('.00020')
    if k<=322:assert total<B('.033')
    if k>=318: out("k "+str(k),*fees,total)
