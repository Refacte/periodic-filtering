"""Replay of More122.md."""
if not __debug__:raise ValueError
from flint import arb as B,ctx
from math import factorial
ctx.dps=130
J,M=2450,21000
cap=B('2e-55')
a=B('6381510e-12')*4096
for d,N,c in [(B('.01'),J,'1.162'),(B('.002'),M,'1.156')]:
    z=(1+d)*J/4095
    u=z/4
    C=(u/u.tan()).sqrt()
    assert (2-C+u/C)/(1-d).sqrt()<B(c)
    assert 3+2*(B(N).log()-(1-d).log()+2*u-((2*u).sin()/(2*u)).log())<N*d
    assert B(2)/N<d and 2*B('1.162')**2/J<B('.0012')
assert 320-8>252 and (320-33-251)*(J-10)>10*J
assert 2*252*B('1.5e10')/B('.81')<B('1e13')
def weight(k):
    return (2*B.pi()**2*4096)**k/(factorial(k-3)*227*226*B('4503063780.4878928094','1e-8'))
def cutoff(k,c):
    eta=(B(M)/J)**(k+33)*10**9*M*(B(c)/(B('.0259')*B(M).sqrt()))**2002
    assert 9*eta<B('1e-56') and 18*eta*B('1e13')<B('1e-600')
    return weight(k)*2*(k+1)*9*88008/B('.81')*eta
o=B('4e-66')+B(2)**-229*10**6+B('1e-69')
j=B('4e-66')+B(2)**-229*10**6+B('1e-60')
assert (77000000+B('4.008'))*o+88008*j<B('1.78e-55')
assert weight(246)*B('8e-1108')/a**246*B('.6144')**4>B('.037')
rows=[(1106,'.000335','.476'),(1110,'.000426','.603'),(1114,'.00053955','.762'),
      (1119,'.0000682','.095'),(1123,'.0000857','.120'),(1127,'.000108','.149'),
      (1131,'.000251','.000593')]
for n,(p,upper,lower) in enumerate(rows,246):
    d=B('1.02')*B(10)**(-p)
    for k in range(228,n):
        alias=weight(k)*cap*a**429/(1-a**429)
        noise=weight(k)*d*4/B.pi()/a**k
        c1=cutoff(k,'1.162')*B('1e-4')
        c2=cutoff(k,'1.156')
        assert c1<B('2.13e-7') and c2<B('6.72e-8')
        assert alias<B('.00011659')
        if k==251:assert noise<B('.00013379')
        assert alias+noise+max(c1,c2)<B(upper)<B('.00054')
    if n<252:
        s=d/a**n
        assert s<B('2.2e-56')
    else:s=B('2.2e-56')*a**429
    obs=s*B('.6144')**4*weight(n)
    assert obs>B(lower)>B('.00054')
    print(n,p,(alias+noise+max(c1,c2)).str(9),obs.str(9))
G=B('4.68e10')
for g,f,u,v,b in [(G,1120,1130,1150,'1.38e-1108'),(560,1120,1130,1150,'1.65e-1116'),
                  (G,1135,1154,1150,'1.54e-1132'),(G,1135,1154,1153,'1.39e-1132'),
                  (560,1137,1150,1150,'2.85e-1136')]:
    t=9*g*(4*B(10)**(-v)+2*(M-J)*B(10)**(1-u))
    w=3000*B(10)**(-u)
    y=B(10)**(-f)
    price=88000*t+8*max(t,w,y)+77000000*w+B('4.008')*y
    assert price<B(b)
    print(f,u,v,price.str(8))
