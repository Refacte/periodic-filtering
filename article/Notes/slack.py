"""Rational checks for the closer integer schedule. Use alongside two.py."""
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("Enable assertions")
assert 7+Q(1,5)>Q(16,5) and 7+Q(1,2)<8 and 4*5==20
assert 3*62+4>14
assert Q("2.2")/16+2048 < 2049
b = Q(1,2**14)
assert Q(".90")**2 > 2*Q(10,64)*b**2
assert (Q(".90")**2-2*Q(10,64)*b**2)**2 > 4*Q(10,64)
assert Q(10,64)<Q(1,4) and b*b*17*14/2 < 1
assert Q(15**2,14**2)<4
assert b*b*9*(17*14)**2/2 < Q(".002")
assert Q(".90")*Q("1.002")/(1-Q(".90")*b)<Q(".91")
assert Q(".98")-2*Q("1.03")/2**62>Q(".97")
assert Q(".97")**2>Q(".91")
assert (10-4*Q("2.2"))/64 > Q(1,64)
assert (3-Q("2.2"))/64 > Q(1,128)
assert Q(".0003")-Q("4.3")*b>Q(1,2**15)
print("PASS strict margins in the uniform slack refinement")

def schedule(k):
    n=(k+1)//2
    L,offset=62,14
    spikes=[]
    for i in range(n,0,-1):
        r=4*(i-1)+(2 if k%2==0 else 0)
        assert L<=5*offset and 2*offset<=L
        spikes.append((r,L,offset))
        L,offset=16*L+20,7*L+4+offset
    spikes.reverse()
    F=[]
    for j in range(2*k+3):
        values=[L*(r-j)+offset for r,L,offset in spikes]
        pos=[v for v in values if v>0]
        assert all(2*(L*(r-j)+o)<=-L for r,L,o in spikes if r<j)
        assert all(a-b>=14 for a,b in zip(pos,pos[1:]))
        F.append(max(values+[0]))
    D=[a-b for a,b in zip(F,F[1:])]
    bound = Q(127,128)*4**(k+1)
    assert D[2*k]==0 and D[2*k-2]==14 and 15<=bound
    if k>=2: assert D[2*k-4]==62 and 63<=bound
    if k>=3: assert D[2*k-6]==252 and D[0]+2<=bound
    for j in range(2,2*k-2,2):
        assert D[j]>=62 and D[j-2]==4*D[j]+4 and 4*D[j]+6<=bound
    assert all(D[j+1]>=62 for j in range(0,2*k,2) if D[j]>=62)
for k in range(1,129):
    schedule(k)
print("PASS 128 closer integer schedules and endpoint width checks")
