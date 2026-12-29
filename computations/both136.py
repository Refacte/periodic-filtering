"""Exact rational checks for the restart comparison with adversarial innovations."""
from fractions import Fraction as F
from pathlib import Path
from math import prod
assert __debug__
lines=Path('read135.log').read_text().splitlines()
rows={int(a[1])-1:tuple(map(int,a[2:])) for a in (s.split() for s in lines) if a[0]=='X'}
assert set(rows)==set(range(270,370))
c=F('1.000001')
fee=F('1e-7')*370**14
assert F(370**2,2*369)*F(370,359)**12<267
assert F('1e-7')*267<F('.00002765')
assert (370**2)*F('1e-7')<1
assert 10*F(1,3)**370<F('1e-7')
assert F(371,370)**14/3<1
def A(t):return prod(t*t-u*u for u in range(1,12,2))
def f(x):return x.numerator*10**12//x.denominator
for h in [370,371]:
    k=h-2
    t=F(226*227,(k-1)*(k-2)*10**8)
    lo,hi=rows[k]
    low=lo*t/c-F('6.7809')
    high=hi*t-F('6.7809')
    assert low>=F('.00002765') and high<F('.0465')
    print(h,'floor initial margin bounds x1e12',f(low),f(high))
    p=F(1)
    for k in range(h,1025,2):
        r=F(k-21,k+3)
        p*=r
        assert p==F(A(h-10),A(k-8)) and p>=F(359,k)**12 and p*(k+3)<=372
        assert A(k-8)*fee/k**14 <= fee/(2*(k-1))-fee/(2*(k+1))
        # all signs independently, not a single correlated path
        low=low*r-fee/k**14
        high=high*r+fee/k**14
        assert 0<low<high<F('.047')*p<=F('17.484')/(k+3)
        if k in [542,543,1023,1024]:
            print(k,'floor product and adverse endpoints x1e12',f(p),f(low),f(high))
        m=k-1
        assert F(m-2,m)-r>F(20,m)
        assert all(F((m-j)*(m-j-1),m*(m-1))>r for j in range(1,11))
    # Coherent replay and a predecessor with the wrong sign of the error.
    r=F(h-21,h+3)
    start=F('5.7809')
    a,b=F(682,100),F(670,100)
    upd=lambda u:r*start+(b-1)-r*(u-1)
    assert 1+upd(a)==b-r*(a-1-start)
    assert 1+upd(a+F(1,3**h))<b-r*(a-1-start)
assert F(11539)/c-1>11000 and F(577)/c>576 and 576-18==558
assert 372*F('.047')==F('17.484')<18
print('PASS both parities and worst error corners to 1024. Infinite induction separate.')
