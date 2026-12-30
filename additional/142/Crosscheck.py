"""Independent exact checks of the scalar and endpoint steps in the two audits."""
from fractions import Fraction as Q
from math import comb
if not __debug__: raise RuntimeError("Enable assertions")
H=Q('0.0025')
assert 1/((2-H)*(1-H))<Q('.51')
assert Q('1.04')*H*Q('1.75')**2==Q('.0079625')<Q('.008')
assert Q('.51')*Q('1.008')<Q('.52') and Q('.52')*Q('1.75')==Q('.91')
assert 1+Q('.60')/Q('2.3')**2<Q('.49')*Q('2.3')
b=Q('.30')
assert 2*b-b*b-(1-b)**2==Q('.02')
t=Q('1.75')*Q('1.95')**2
assert t>821*b**4 and t>107*b**3*Q('2.3')
assert Q('4.6')*b**3/Q('1.95')**2<Q('.033')
assert Q('1.02')*H*Q('.033')**2<Q('.000003')
assert Q('.52')*Q('.033')+Q('.89')<Q('.91')
print("PASS ratio contradiction and contraction")
# Direct antiderivatives on the original coordinate. Right integral has weight (2-v).
def integral(a,b,c,j):
    return c*(b**(j+1)-a**(j+1))/(j+1)-(b**(j+2)-a**(j+2))/(j+2)
def moment(poly,right):
    a,b,c=(Q(1),Q(2),Q(2)) if right else (Q('.31'),Q(1),Q(1))
    return sum(v*integral(a,b,c,j) for j,v in enumerate(poly))
def septic(k):
    # integrate 140*u^3*(1-u)^3 from zero to v/k
    return [0]*4+[Q(140*(-1)**i*comb(3,i),(4+i)*k**(4+i)) for i in range(4)]
def check(poly):return moment(poly,False),moment(poly,True)
I,L=check([0,1])
assert L/I<Q('5.5') and Q('.174')+Q('.015')/I<Q('.31')
J,P=check([0,4,6,4,1])
assert P/J<13 and 15*Q('.015')/J<Q('.31')
assert check([0,0,0,0,1])[0]>Q('.015')
assert check(septic(2))[0]>Q('.015')
u,v=check(septic(3))
assert u>Q('.0076') and v<Q('.194') and sum(septic(3))<Q('.174')
assert check(septic(4))[1]<Q('.139')
assert sum(z*integral(Q(0),Q(1),Q(1),j) for j,z in enumerate(septic(1)))==Q(5,36)
print("PASS persistence integrals and exceptional k=3")
# Maximize separately at the two vertices of the joint Y+J budget.
for row in [('.015','.139','5.5','.10','.24'),('.015','0','13','.10','.24'),('.0074','.194','6.7','.07','.205')]:
    h,p,c,a,b=map(Q,row)
    upper=max(Y+(p+c*(h-Y)-Q('.35'))*v+v*v/2 for Y in [0,h] for v in [a,b])
    bad=Q('.5')-(b-a)*(2-b-a)
    assert upper<0 and bad<Q('.275')
    print("PASS endpoints",upper,"sign ceiling",bad)
assert Q('.015')+(Q('.139')+Q('5.5')*Q('.015')-Q('.35'))*Q('.24')+Q('.24')**2/2>0
print("PASS regression trap for spending the joint budget twice")

