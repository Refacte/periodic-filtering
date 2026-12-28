"""Independent scalar checks for Theorem 144 at edition 115.
Run with python-flint in the edition root. No orbit or chart code is imported.
Assumes the analytical reductions in MultiAudit115 and the displayed input balls.
"""
import re
from pathlib import Path
from flint import arb as B,ctx
if not __debug__: raise SystemExit('enable assertions')
ctx.prec=240
r=B(2)**-24
M=B(5000)
pi=B.pi()
x=B('.00064')
norm=B('1.001')
assert norm*r*B('2.1')*M*B('1.005')<x
assert (x+2/(B('.995')*56))/(1-x)<B('.037')
assert (B('.01')+2*r*(B(56).log()+pi)+2*x/(1-x))/56+x/(1-x)<B('.001')
assert 1/B('.995').sqrt()<B('1.005')
assert B('1.005')/B(56).sqrt()<B('.135')
assert B('1.005')*(M/(B('.9')*M-8-2*((B('4.04')*M).log()+pi))).sqrt()<B('1.1')
# exprel(hD)-1 <= |hD|/(1-|hD|)
t=B('1.22')
v=-B('.9').log()
assert (1+2*v)/(1-2*norm*r)<t
assert (2*v+2*norm*t)/(1-2*norm*r)<B('2.7')
assert norm*t/(1-norm*r*t)<B('1.23')
a=B('.135')
assert norm*t*(1+B('1.23')*r)+a*a*(B('2.7')+B('1.23')*t)<B('1.31')
assert B('1.31')/B('.91')<B('1.45')
assert a/B('.9').sqrt()<B('.143')
assert a*B('1.45')/(2*B('.9')**B('1.5'))<B('.2')
print('PASS time contraction, outer tenth, shift perturbation')
assert B('2.22').exp()<10
assert B('2.4')*B('5.5')*10+B('1.13')*B('5.5')*B('42.2')<396
assert B('1.13')*B('5.5')*20<130 and B('1.13')*B('6.5')*10<74
assert 2*(2*74+396+12)<1200
assert B('1e-7')+r<B('1.6e-7') and 2*r<B('1.2e-7')
assert 1200*B('1.2e-7')*7+130*B('1e-6')<B('.0012')
assert 1200*B('1.6e-7')*2<B('.0004')
assert (B(1)/6+3*B('.0004'))/(1-3*B('.0012'))<B('.17')
assert 4*B('1e5')*3*((1-B('1e-11'))**-4-1)/B('.01')<B('.005')
assert B('1e4')/(1-a/B('.2'))<B('2e5')
d=250*B(56)**B('1.5')*2*10**5*(B('5.025')/B(56).sqrt())**200
assert d<B('5.37e-25')
assert 5*(B('1e-18')+d)/(1-B('1.04')/4)<B('7e-18')
assert B('7e-16')/B('8e-19')<10**4
print('PASS matrix, nonlinear and free defect bounds',d.str(13))
W=(B('5.5')/M.sqrt())**200
assert B(4)**(-M/10+4)<W
assert 10**14*M**B('2.5')*W<B('1e-19')
assert (1/(B('.23')*B(68).sqrt()))**61<B('1e-15')
amp=(68*pi).exp()
dyadic=amp*10**26*M**B('2.5')*W*(2/r)**10/(1-B(2)**B('-87.5'))
alias=r**-10*amp*((-132*pi).exp()/(1-(-120*pi).exp())+(-171*pi).exp()/(1-(-190*pi).exp()))
assert dyadic<B('2.88e-19') and alias<B('8.46e-16')
w=B(2600)**B('1.5')
force=(2*10000+130)*w*B('1e-220')
assert force<B('4e-211')
finite=amp*r**-10*(B('4e-211')*10**12+10**6*w*B('1e-215'))
assert finite<B('1e-32')
assert finite+dyadic+alias<B('1e-11')
print('PASS dyadic, alias, finite',dyadic.str(11),alias.str(11),finite.str(11))

def balls(line):
    return [B(x) for x in re.findall(r'\[[^]]*\]',line)]
K,L=balls(next(x for x in Path('endpoint111.log').read_text().splitlines() if 'K, L' in x))
b=L-K
assert B('4503063780.489','.004').contains(b)
J=[]
for line in Path('multi115.log').read_text().splitlines():
    if line.startswith('J '):
        assert int(line.split()[1])==len(J)
        left,right=balls(line)
        J.append((left,right))
assert len(J)==11
fixed=[line.split() for line in Path('diag114-34.txt').read_text().splitlines() if line.startswith('amplitudes ')]
def H(n,j):
    l,u=J[j]
    return -(-1)**j*l-(-1)**n*u
A=2*pi*pi
R=B('.202895118378028313')
for n in (229,230):
    for j in range(11):
        _,i,x,y=fixed[j]
        assert int(i)==j
        h=H(n,j)
        assert h>0 and abs(h/(-(-1)**j*B(x)-(-1)**n*B(y))-1)<B('1e-7')
        assert (228-j)*R*H(n+1,j)>2*A*h
    assert H(n,0).overlaps((L+(-1)**n*K)*pi)
    assert 577<H(n,1)*A/(pi*b)<578
    assert 206000<H(n,2)*A**2/(pi*b)<206100
print('PASS rounded intervals alone verify both parities, normalizations, conservative 228-j doubling')
for n,a,b in ((229,'.77221','.77222'),(230,'1.78441','1.78442'),(231,'4.14226','4.14227'),(233,'22.6271','22.6272')):
    t=B(1)
    U=H(n,0)
    for j in range(1,11):
        t=t*A/(n-1-j)
        U+=t*H(n,j)
    U/=pi
    g=B('.0485')/(n*B(n).sqrt()*R**n)
    g*=A
    for j in range(1,n-1): g*=A/j
    assert B(a)<U/g<B(b)
    print('PASS ratio and difference',n,(U/g).str(12),(U-g).str(11))
