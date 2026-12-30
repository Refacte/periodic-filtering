"""Independent rational tests for the reference box, growth and selected lags."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

def root(x,s):
    n=10**55
    v=isqrt((x*n*n).__floor__())
    assert v*v<=x*n*n<(v+1)**2
    return F(v+int(s>0),n)

# Read just the seed integers. Reconstruct the two hat integrals from
# lengths of the positive arcs, without using the formulas of flat.py.
txt=Path(__file__).with_name("flat.py").read_text("utf8")
u,*xs=(F(int(i),10**28) for i in txt.split('seeds = """')[1].split('"""')[0].split())
assert len(xs)==55
xs.extend([F(3,16)]*3)
rad=F(1,10**24)
def ab(x,y,s):
    r=1+x-y
    v=root(r*r-4*x,-s)
    a=(r-v)/2
    b=(2-r-v)/2
    assert 0<a<1 and 0<b<1 and a+b<1
    return 2*a-a*a+b*b-F(1,2),a*a+2*b-b*b-F(1,2)
gaps=[]
for i in range(58):
    for s in [-1,1]:
        q=u+(s if i==0 else -s)*rad/5
        b=root(q*(2+q),-s)
        x0=(1+q)*b
        x=x0 if i==0 else xs[i-1]+s*rad
        y=xs[i]-s*rad
        a=ab(x,y,-s)[0]
        left=2*b-b*b+q*q-F(1,2) if i==0 else ab(x0 if i==1 else xs[i-2]-s*rad,x,-s)[1]
        gaps.append(s*(a+left))
assert len(gaps)==116 and min(gaps)>rad/2
print("PASS 116 faces via positive arcs at denominator 10^55")

# Independent entry exclusion on a nonuniform grid. No rounding in T or L
# except directed integer square roots. We use a finer grid at the top.
def gap(i,j):
    l,v=F(i,100000),F(j,100000)
    T=1-root(F('.40808')+l*l,-1)
    m=F('.23621')/(1-l)
    L=3*(T-m)/((1+m-v)*T+F('1.256')*m)
    assert 0<L<F('.55') and 0<m<T
    C=F('.312')
    if L < F(1,7):C=F('.280')
    if L < F(9,118):C=F('.270')
    # Square only with both sides positive
    R=1-v*(1-m)*(3-(2+m-v)*L)/((3-5*L)*(1-C))
    assert R>0
    return R**2-T**2-v*(2-v)-C**2
grid=list(range(0,21000,23))+list(range(21000,23401,5))
assert grid[0]==0 and grid[-1]==23400
assert min(gap(i,j) for i,j in zip(grid,grid[1:]))>0
print("PASS",len(grid)-1,"alternate squared entry tests")
# Propagation in the worst ratio. Verify each sign separately.
for c,ratio,loss,amp in [('1.32','.43',F(135,300),'1.40'),
                            ('1.27','1.5',0,'1.90'),
                            ('1.27','1.5',F(271,790),'1.26')]:
    assert F(c)-F('.141')*F(ratio)-loss>F('.551')*F(amp)
    assert (F('.470')*F(ratio)+F('1.154'))/F(amp)<F('1.50')
assert F('1.90')*F('1.26')>2 and F('.05')/F('.42')<F('.20')
print("PASS signs, growth and paired continuation")

H=F(1,400)
assert 2*F('.30')**3/(F('.70')*F('1.95'))**2<F('.03')
assert F('.51')*F('1.75')*(1+4*H*F('1.75'))<F('.91')
assert H*F(8,7)/F('.70')**2<F('.006')
assert F(8,7)/F('.994')**2<F('1.16')
assert F('1.16')**4/F('1.95')**2<F(1,2)
assert H**4/2==F(1,51200000000) and (H**4/2)**4/2<F('7.276e-44')
assert 2/F('.688')**2*2<10 and 2/F('.70')**2<6
assert F(5,256)+F('.0017')<F(1,4)-F('.312')**2
assert F(1,2)*F('.688')/2>F(1,8)
L=8192
assert 80*L*L<2**48
for dist,cap in [('3.125','.013'),('2.1875','.009')]:
    assert F(dist)/256<F(cap)
assert 670<256*3
assert 4*(256*F('.112')-F('1.5'))>=108
assert 4*(256-F('1.5'))>=1000
for loss,power in [('.75',194),('.036',11)]:
    assert F(loss)+F(44,L)<F(power,256)
assert 1250<2**32 and 26*256>1000>960 and 108>104
assert 195*32==6240 and 12*32==384
print("PASS pole drops, hierarchy, two-pole and geometric block margins")

M=2**20
assert 16*(17*M)**2*16<2**M and M>2**16
assert 96**4*M**8<=M**12 and 2**48*M**8<=M**12
assert 17*M<2**25 and 4*isqrt(M)>24*25+1 and M//8>24*20+1
assert 1250*M**24<=M**48 and F(8,3*isqrt(M))<F(1,2)
assert F(1,8)*16<7 and F('7.5')+F(4,isqrt(M))<8
assert 6*2**9<=2**12 and 12*20+1<M
assert 4*M//16==2**18
print("PASS explicit starting scale and fourth-root error allowances")

u=F(684016857231876833851,10**24)
x=root(u,-1)
y=root(u+rad,1)
lo=root(2*x+u,-1)
hi=root(2*y+u+rad,1)
assert F('.0261537')<x<y<F('.0261538')
assert F('.2301987')<lo<hi<F('.2301988')
assert F('.40808')<lo*(2-lo)+u<hi*(2-hi)+u+rad<F('.40833')
assert F('.23621')<(1+x)*lo<(1+y)*hi<F('.237')
z=F('.2308')
assert z*z<1-F('.973')**2 and z*(2-z)>F('.40833')
assert z*F('1.027')>F('.237') and z+F('1.027')>F('1.256')
h=F('.027')**2
assert h*2400<F('1.75') and h**4/2<F('1.413e-13')
assert (h**4/2)**4/2<F('1.989e-52')
print("PASS universal arc bound and strengthened width exclusions")
