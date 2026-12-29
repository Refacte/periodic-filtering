"""Independent exact audit of Section 940, including the corrected next-slot scale.
Consumes read135.log, the historical log and the raw measured positions.
"""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from integer134 import Q,transform,inputs,dot
from docket134 import read,stats
assert __debug__
def first(p):return Path(p).read_text().splitlines()
old=first('read134.log')
new=first(Path(__file__).with_name('read135.log'))
assert len(new)==len(old) and [i for i in range(len(old)) if old[i]!=new[i]]==[len(old)-2]
assert old[-2].startswith('next center') and new[-2].startswith('next center')
rows=[tuple(map(int,v.split()[1:])) for v in new if v.startswith('X ')]
assert [n for n,_,_ in rows]==list(range(271,371))
assert all(0<l<u for n,l,u in rows)
a0=226*227
scale=10**8
c=F('1.000001')
g={n-1:(F(l*a0,(n-2)*(n-3)*scale),F(u*a0,(n-2)*(n-3)*scale)) for n,l,u in rows}
reserve,k=min((v[0]/c,k) for k,v in g.items())
def gap(k):
    r=F(k-21,k+3)
    t=g[k][0]-r*g[k-2][1]
    assert t>0
    return t/c-1+r
delta,j=min((gap(j),j) for j in range(272,370))
assert (reserve*scale//1,k,delta*scale//1,j)==(678092765,369,28848543,369)
assert delta-F('2.35e-9')>F('.288484')
print('PASS only next diagnostic changes, 100 boxes and 98 gaps, minima x1e8',reserve*scale//1,k,delta*scale//1,j)
def atan(n):
    x=sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(24))
    return x,x+F(1,49*n**49)
l,u=atan(5)
r,s=atan(239)
Alo,Ahi=F('19.73920880217871723766898199'),F('19.73920880217871723766898201')
assert Alo<2*(16*l-4*s)**2<2*(16*u-4*r)**2<Ahi
b=F('4503063780.4878928094')
blo,bhi=b-F('1e-8'),b+F('1e-8')
rho=F('59e-7')
def Wlo(j):return Alo**j/bhi/factorial(j-1)
def Whi(j):return Ahi**j/blo/factorial(j-1)
M=21000
J=2450
assert M<145**2 and F(2,1-F('.002161'))<F('2.006')
for L,K,d,goal in [(2351,369,30760,'2.35e-9'),(4001,543,24620,'6.10e-36')]:
    wall=F(M,5)*F(1155000**2,M*d*d)**((L+1)//2)
    a=F(J,4096*M)
    upper=F('2.006')*9*M*145*Whi(K)*wall/a**K
    assert 2*K+5<L+1 and Alo>a*K
    assert upper<F(goal)
    print('2V/lambda upper, scaled ceil x1e44',L,K,-((-upper*10**44)//1))
p=Path('circle134')
obs=read(p,489,2351)
a,b=stats(obs,489)
assert a<F('5.06523e-1615')
phase,weighted=transform(inputs(p))
z=F(dot(phase,weighted,370),489*Q**2)
eps=F(1,10**1660)
f0=Wlo(370)/rho**370
f1=Whi(370)/rho**370
assert F('6.74201689')<f0*(z-eps)<f1*(z+eps)<F('6.74201690')
assert F('27.99524683')<f0*a<f1*a<F('27.99524684')
print('PASS Gaussian integer dot 370 and rational multiplier. Lower floors x1e8',f0*(z-eps)*scale//1,f0*a*scale//1)
