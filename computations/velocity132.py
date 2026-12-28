"""Constants for the signed critical adjoint. Low identities are proved in the paper."""
from fractions import Fraction as q
from pathlib import Path
from hashlib import sha256
from flint import arb as B
assert __debug__
raw=Path('infinity100.py').read_bytes()
assert sha256(raw).hexdigest()=='2f478a91eb94e164edcf7572a67b6fb41d372075e0925862b1fb97377669d621'
ns={}
exec(compile(raw.decode('utf-8-sig').split("print('PASS transformed")[0],'critical','exec'),ns)
t=[x/ns['H0'] for x in ns['H']]
w=B('.0205')
def rest(i,m):
    return (sum(abs(t[i][j])*w**j for j in range(m,32))+B(10)**16*(5*w)**32/(1-5*w))/w**m
assert all(a.prec>=32 for a in t)
assert t[0][2].contains(B('1.5'))  # consistency only
u,p,g,r=t[0][3],t[1][2],t[2][1],t[3][0]
omega=p/(1-r)
theta=u+omega*g
assert B('.72')<omega<B('.73') and 1<theta<B('1.02')
assert 0<r<B('.022') and abs(g)<B('.152')
for a,d,x in [(0,3,'1.22'),(1,2,'.722'),(1,3,'.715'),(2,1,'.164'),(2,2,'.603'),(3,0,'.023'),(3,1,'.038')]:
    z=rest(a,d)
    assert z+B('1e-14')<B(x),(a,d,z)
    print('critical remainder',a,d,z.str(9))
print('omega theta',omega.str(12),theta.str(12))
assert (t[0][4]-w*rest(0,5)-B('1e-14'))>B('4.59')
assert rest(0,4)+B('1e-14')<B('4.91')
q0=q(1,2450); d=q('.0205')
assert q0<d*d and 1/(1-q('1.89')*q0)<q('1.001')
assert q('1.89')/(1-q('1.89')*q0)<q('1.90')
V=1+q('1.001')*q0
assert V<q('1.00041')
for b,h in [(50,2),(2,q('.8')),(q('.8'),q('.8'))]:
    assert q('1.5')-(q('1.22')+q('.164')*b)*d>1
    assert (q('.722')+q('.023')*b)*V<h
assert q('1.5')+(q('1.22')+q('.164')*q('.8'))*d<q('1.54')
base=V**2*(q('.715')+q('.8')*q('.038')+q('.73')*(q('1.54')+q('1.001'))*d)
assert base<q('.79') and q('.022')*V**2<q('.023')
assert (q('.79')+q('.023')*(q('.79')+q('.023')*77))<1
assert q('.79')+q('.023')<1
err=q('.152')+q('.603')*q('.8')
assert q('4.59')-err>q('3.95') and q('4.91')+err<q('5.55')
rem=q('1.5')*q('1.90')+q(3,8)*q('1.001')**2
cross=q('.51')*d*(q('1.5')+q('1.02')*d)
assert (rem+cross)/(1-q('.51')*d**3)<q('3.26')
assert (q('.37')-cross)/(1+q('.51')*d**3)>q('.35')
assert V*q('.37')**2<q(3,8)**2
assert 1+q('1.5')*q0+q('1.02')*d**3+q('3.26')*q0**2<q('1.001')
assert q('.6')*q('1.001')<q('3.95')-q('3.26')
assert q('5.55')-q('.35')<q('5.3')
assert q('5.3')/2453<q('.002161')
print('PASS uniform normalization, ratio increase and exceptional mass < .002161')
from itertools import product
for wts in [[q(1,3),q(2,3),q(5,6),q(1)],[q(7,10)]*4]:
    for values in product((-7,0,2,13),repeat=4):
        partial=[sum(values[i:]) for i in range(4)]
        v=sum(a*b for a,b in zip(values,wts))
        assert v==wts[0]*partial[0]+sum((wts[i]-wts[i-1])*partial[i] for i in range(1,4))
        assert v<=wts[-1]*max(partial)
print('PASS 512 signed tail identities')
