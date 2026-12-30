"""Exact dimension budgets for a requested number of absolute bits.
These are conservative real optimization dimensions, not iteration counts.
"""
from fractions import Fraction as F
import sys
if not __debug__:raise RuntimeError('Enable assertions')

def dimension(a):
    if type(a) is not int or a<0:raise ValueError('expected nonnegative integer bits')
    T=20005*(3*a+13)+42
    T+=1-T%2
    p=72*(T+9)*4800**2*10**12*2**(4*a+12)
    def ok(r):return p*3**r<=5**r
    l,h=0,1
    while not ok(h):l,h=h,h*2
    while h>l+1:
        m=(l+h)//2
        if ok(m):h=m
        else:l=m
    assert h>0 and ok(h) and not ok(h-1)
    assert T%2==1 and T>=20005*(3*a+13)+42
    return h,T,T+4+2*h

def test():
    # (1-1/20000)^20000 < 1/2 by the binomial lower bound
    assert 1+F(20000,19999)>2 and F(4,5)**5<F(1,2)
    assert F(729,10**6)*2400<F('1.75')
    assert F(1,600)>F(1,700) and F(1,600)<F(1,500)
    assert F('.312')**2+16*F(1,2400)+F('.000685')<F('.33')**2
    assert F('2.32')/2400<F('.001')
    assert F(2,2400)<F('.0025')*(F('.688')**2-F('.13'))
    assert F(2)<F('2.32')*(F('.9975')**2-F('.13'))
    assert F('.67')**2*F('.999')>F('.44')
    assert F('2.04')*F('.72')**2+F('.26')*F('.44')<F('.85')*(F('.72')**2+F('1.99')*F('.44'))
    assert F('.72')**2+2*F('2.32')+F('2.32')**4/2400**3<6
    assert F(6,2400)<F(1,2)
    assert F('.009')*F('.491')/2>F('.002')
    assert F('.001')**3*F('.999')>F(8,10**12)
    assert F(32*3,2*4096)<F(1,4)**3 and F(8**3,4096)==F(1,2)**3
    for a in list(range(257))+[512,1024,4096]:
        r,T,n=dimension(a)
        if a in (0,10,20,40,100,1024):print(a,r,T,n)
    print('PASS 260 minimal integer pair budgets and the scalar inequalities')

if __name__=='__main__':
    if len(sys.argv)==1:test()
    else:print(dimension(int(sys.argv[1])))
