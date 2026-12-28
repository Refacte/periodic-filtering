"""Two finite returns. Package root, assertions on."""
from pathlib import Path
from hashlib import sha256
import io,contextlib
if not __debug__:raise ValueError
src=Path('reachcheck124.py').read_bytes()
assert sha256(src).hexdigest()=='6db20a0567d4a441271247e98d186bdd4ef6381e46d9aeb8420a756152d07813'
s=src.decode().split('def check(g,old):')[0]
assert s.count('.00034')==2
with contextlib.redirect_stdout(io.StringIO()):
    exec(s.replace('.00034','.00036'))
assert (J,M)==(2450,21000)
N=19000
g=B('1.17')
x=g*r
t,disp=time(x,N,B('1.89'))
assert B.pi()<t<2*B.pi() and -t.sin()>B('.74') and disp<B('30.4')
_,small=time(x,3000,B('1.89'))
assert small<21
for j,q,h in [(J,21,'.02396'),(3000,32,'.02396'),(N,32,'.0198')]:
    u=(j+q)*x/(1-x)
    assert max(initial(u),u/B('.74'))<B(h)**2*(j-q)
sj=B('.02396')
top=B('.02398')
d0=B('.00036')
assert 2*sj**2<B('.0012')
assert terms(d[0],x,1)+tail(x)<d0
assert terms(d[2],x)+tail(x)<B('1.89')
z=x/B('.007')
ct=B('.207')*z**63/(1-z)
for row in rows:
    assert sum(terms(v,x,1)*B('.024')**i for i,v in enumerate(row))+ct<B('.02')*x
shift(x,top,B('2.12'),B('4.26'))
assert (B('.038')**2+x/(1-x))*B('1.03')<B('.01')
assert B('.038')/B('.99').sqrt()<B('.04')
assert B('.207')/(1-z)<B('.22')
assert B('.22')*B('.6')**270+B('.024')**61/B('.23')**61<B('1e-40')/J
G=(1+B('2.4')*top*top+transfer(x,d0))**(N-J)

# No terminal chart switch in the auxiliary problem.
H=3*G*2*(N-J)*200000*(B('.024')/B('.038'))**642
comp=3*(H+B('.22')*(sj/B('.04'))**270+ct)
rate=10**6*tail(x)/(B('.001')-tail(x))
print('N time, early time, product, homotopy, converted, rate',*[t.str(7) for t in (disp,small,G,H,comp,rate)])
assert G<B('2e14') and H<B('1e-90') and comp<B('1e-60') and rate<B('1e-84')
v=(g/2)**230/(1-g/2)
L=B('1.4e10')
assert L*(B('1e-76')+v*10**12+B('1e-57')+B('1.6e-20'))<B('1e-9')
assert B('.501')*L*(v+B('1e-9')/(1-B('1e-9')))<8
ordtail=3000*(B('3.5e-48')*3000*(g/2)**230+1000*(g/4)**230/(1-g/4))
t=g.log()/B(2).log()
def interpolate(x,y):return B(x)**(1-t)*B(y)**t
o=interpolate('1.8e-67','1.2e-49')+ordtail+rate
term=interpolate('4e-66','3.5e-48')+10*(g/3)**230/(1-g/3)+comp
fold=B('4e-80')+10**6*(g/4)**230/(1-g/4)+rate
mx=max(o,term,fold)
assert mx*B('1.5e10')<B('1e-37')
cap=77000000*o+88000*term+B('4.008')*fold+8*mx

print('N ordinary terminal fold cap',*[t.str(8) for t in (o,term,fold,cap)])
assert mx<B('1e-60') and cap<B('1e-54')
# Through N the common part carries differences with no repeated truncation charge.
x=B('1.033')*r
t0,u=time(x,M,2)
assert -t0.sin()>B('.82') and u<32
t,_=time(x,N,2)
assert max(initial(t),t/B('.82'))/(N-32)<B('.0177')**2
assert B('.131')/(1-x/B('.003'))<B('.15') and B('.149')/(1-x/B('.006'))<B('.175')
g0=(1+B('2.4')*B('.0237')**2+transfer(x,B('.00031')))**(M-J)
w=B('.0177')
e=9*g0*(B('.7')*(w/B('.032'))**642+B('.6')*(w/B('.026'))**952+2*(M-N)*200000*(w/B('.038'))**642)
print('M to N product, terminal discrepancy, projected difference',*[t.str(8) for t in (g0,e,e*88008)])
assert g0<B('1e16') and e*88008<B('1e-112')
print('PASS two disk bounds 1.17 and 1.033')
