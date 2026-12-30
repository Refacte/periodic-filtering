"""Exact scalar checks and schedule tests for the additive-two construction."""
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Enable assertions")

def h(x):
    return x*(2-x)

# Moment mixture. The slow exponential is above the tangent 1-t.
assert 1-Q(6,1024)>Q(".99")
assert Q(14,62)>Q(1,5) and Q(14,62)<Q(1,2)
assert 7+Q(1,5)>Q(16,5) and 7+Q(1,2)<8 and 6*5==30
# Bound the earlier spikes by grouping pairs of consecutive integers.
assert Q(4,2**31)<Q(".001")
assert 1+Q(1,2**14-1)+Q("1.001")/2**14 < Q("1.01")
assert Q(".97") < Q(99,101) < Q(101,99) < Q("1.03")
assert Q(4*62**2,2**62)/(1-Q(63**2,2*62**2))<Q(".01")
assert 1/Q(".49")+Q(".01") < Q("2.1")
assert 8*62**2*Q(".99")+Q(".01") < 9*62**2*Q(".99")
assert 8*62*Q(".99")+Q(".01") < 9*62*Q(".99")
# Uniform large-rate bounds. These sequences decrease from 62 onward.
assert Q(63**4,62**4)<2 and Q(15**2,14**2)<2
assert Q(9*62**2,2)*Q("1.03")/2**62 < Q(".001")
assert Q(4*62**2,2**31)<Q(".001")
assert Q(".999")/Q("1.01")>Q(".98")
assert Q(".98")-2*Q("1.03")/2**62 > Q(".97")

# Short-arc estimate, including the nearly nonnegative incoming cell.
assert Q(".0021")+Q(".0017") < Q(".004")
assert Q(".312")**2+Q(".004")<1
assert Q(".004")/Q(".32")==Q(".0125")
assert Q(".025") < Q(".16")**2
assert Q(".025")**2+Q(".312")**2<1
assert Q(".16")**2+Q(".004")<(1-Q(".827"))**2

# Entrance at zero. The first two cases use 2.2 and 4.3, respectively.
b=Q(1,2**14)
assert 2*Q("1.03")*b/(1-Q(".312"))**2<Q(".001")
for a,c in [(Q("1.001"),Q("2.2")),(Q(2),Q("4.3"))]:
    assert 2*a*Q("1.03")/Q(".999")**2<c
    assert 2*a*Q("1.03")/Q(".99")+12048*b**3 < c

# Forward induction. Bounds reduced to delta=14 using monotonicity.
L=17*14
assert (6*Q("1.03"))**4<2048
assert Q("2.2")/64+2048<2049
assert 625*2049<34**4 and 34*b<Q(".0021")
assert (100-2*2049*b**2)**2>4*2049 and 100>2*2049*b**2
assert 100*b**2*9*L/(1-100*b**2)<Q(".002")
assert (1-10*b)**2-Q(".002")>Q(".99")

# Strict lower bounds and the terminal loss.
assert (Q(".66")**2-2*Q(3,64)*b**2)**2>4*Q(3,64)
assert Q(".66")**2>2*Q(3,64)*b**2
assert Q(3,64)<Q(1,16) and L*b*b/4<1
assert b*b*9*L**2/4<Q(".002")
assert Q(".66")*Q("1.002")/(1-Q(".66")*b)<Q(".67")
assert Q("1.98")*Q(".827")*(1-Q(".16"))/2>Q(".67")*Q("1.01")
assert Q(".97")**2>Q(".67")
assert (3-Q("2.2"))/64>Q(1,128)
z=Q(".0003")
assert (Q(".03525")-2*z)**2>4*z
assert Q(".03525")<min(Q(".188")**2,h(Q(".018")))
assert Q(".018")**2+h(Q(".188"))+z<Q(".342")
assert Q(".342")+Q(".0017")+Q(".312")**2<(1-Q(".335"))**2
assert Q("1.98")*Q(".335")*(1-Q(".312"))/2>Q(".22")
assert Q(".188")*(Q("2.1")/2+Q(".018")*Q("2.1")/(1-Q(".188")))<Q(".21")
assert z-Q("4.3")*b>Q(1,2**16)
print("PASS additive-two decimal bounds with rational arithmetic")

def schedule(k):
    n=(k+1)//2
    L,offset=62,14
    spikes=[]
    for i in range(n,0,-1):
        r=4*(i-1)+(2 if k%2==0 else 0)
        assert L<=5*offset and 2*offset<=L
        spikes.append((r,L,offset))
        L,offset=16*L+30,7*L+6+offset
    spikes.reverse()
    F=[]
    for j in range(2*k+3):
        values=[L*(r-j)+offset for r,L,offset in spikes]
        pos=[v for v in values if v>0]
        assert all(L*(r-j)+o<=-L//2 for r,L,o in spikes if r<j)
        assert all(a-b>=14 for a,b in zip(pos,pos[1:]))
        F.append(max(values+[0]))
    D=[a-b for a,b in zip(F,F[1:])]
    assert D[0]==4**(k+1)-2 and D[2*k]==0 and D[2*k-2]==14
    assert all(D[j-2]==4*D[j]+6 for j in range(2,2*k,2))
    assert all(D[j+1]>=62 for j in range(0,2*k,2) if D[j]>=62)
    assert all(D[j-2]+1<4**(k+1) for j in range(2,2*k,2))
for k in range(1,129):
    schedule(k)
print("PASS 128 integer schedules, including both parities and the single-block boundaries")

