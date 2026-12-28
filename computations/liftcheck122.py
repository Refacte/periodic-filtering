"""Lifted scalar solve and simultaneous correction bounds. Run at edition root."""
from flint import arb as B,ctx
from pathlib import Path
from hashlib import sha256
import sys
sys.path.insert(0,str(Path.cwd()))
if not __debug__:raise RuntimeError("enable assertions")
# Low slots of precisely the same held polynomials as in the large radius test.
# Change the weight from 2^-11 to 2^-17, preserving the original dyadics.
src=Path('larger119.py').read_bytes()
assert sha256(src).hexdigest()=='8fa7e0e18e234d3777991d1733bf7a950ddf260d7791f3cd649f9aef09b3fef2'
src=src.decode().replace('\r\n','\n')
src=src[:src.index('    # Positive sign')]
def replace(s,t):
    global src
    assert src.count(s)==1,s
    src=src.replace(s,t)
replace("K,J=229","K,J=18")
replace("    assert power==11","    assert power==17")
replace('    print("time",','    assert norm(res(u))<B("1e-93") and norm(u-J)<B(".02")*J\n    print("time",')
replace("    assert vn(zJ)<B('3.4e-48')","    assert vn(zJ)<B('2e-82')")
replace("    assert mxz<B('1.2e-49')","    assert mxz<B('1e-80')")
exec(compile(src+"\nmain('jets118.gz',17)\n",'low_slots','exec'),{})
ctx.prec=192
ten=B(10)
r=B(2)**-12
R=2*r
w=B(2)**-17
J,M=2450,21000
assert B("6381510e-12")<w
def invE(j):
    t=(j+32)*w/(1-w)
    assert t.exp()-1<2*t
    return 1/(2-(t.exp()-1)/t)
assert invE(M)<B("1.10")
assert invE(M)/(M-32)<B(".008")**2
assert invE(J)/(J-32)<B(".0205")**2
d=B("1.24")*w
la=(B("4.4")+B("41.4")*B("1.002"))*d*d/(2*(B(".05")-d))
ls=B("22.5")*B("1.002")*(B(".02")*w+B(".001")/J)+B("4.6")*(B(".052")*w+B(".001")/J)+B("1.4")*(B(".013")*w+B(".0001")/J)
fee=B("1.75")*w+B(".05")/J
assert (B(".48")*d+B("1.1")*(la+ls))/B(".99")<fee
G=B(1)
for j in range(J,M):G*=1+B("2.4")*B("1.10")/(j-32)+fee
assert G<560
C=3*560*(4+2*(M-J))
assert C<62400000
print("PASS small-circle transfer",G.str(9),"physical forcing",C)
# Use the old global transfer to compare with the 641 chart.
ret=3*B("4.68e10")*(B(".6")*(B(".008")/B(".026"))**642+2*(M-J)*200000*(B(".024")/B(".038"))**642)
assert ret<B("1e-105")
rate=2*(w/B(".01"))**63/(1-w/B(".01"))
assert rate<B("1e-190")
assert 10**6*rate/(B(".001")-rate)<B("1e-180")
dt=B("1e-93")+10*rate
assert 6*dt/(1-2*dt)<B("1e-91")
ref=B("4e-80")+B("1e-91")+B("3.5e-48")*(w/R)**19+10**6*(w/R)**230/(1-w/R)
assert ref<B("4.1e-80")
err=3*(ret+B(".22")*(B(".0205")/B(".040"))**270+B("1e-92"))
assert err<B("2.8e-79")
start=B("1.5e10")*(ref+err+B("1e-180"))
assert start<B("5e-69")
assert B(".108")*start+B("5.21e15")*B("1e-85")<B("1e-68")
print("PASS reference, terminal change, initial error",*(v.str(9) for v in (ref,err,start)))
# Unit input for the expanded system includes the fixed P at J.
tau=B("1e-37")
assert B(".054")+3*tau<B(".06")
assert B(".8")+2+B(".06")<3
for k,m in [(1,1000),(2,1000),(3,10000)]:
    assert 2**k*(3**k+1)*(4+k)*B("1.2").exp()/B(".94")**2<m
    assert 6*B(".054")/B(".4")**k<m
assert B("1e6")*(3/B(".01"))**2<B("1.6e11")
assert B("1e6")*(4/B(".01"))**3<=B("6.41e13")
for low,high,price in [(3000,1,"3e18"),(B("1.6e11"),1000,"3e21"),(B("6.41e13"),10000,"1e24")]:
    z=B("1.5e10")*max(low,3*C*high)
    assert z<B(price) and C*high+B(".108")*z<B(price)
    print("PASS expanded inverse action",z.str(9),"<",price)
for base,price in [("3e18","3.1e18"),("3e21","3.1e21"),("1e24","1.1e24")]:
    assert B(base)/(1-B("3e21")*tau)<B(price)
def iterate(schedule):
    a=B("1e-68")
    for p,q in schedule:
        b=B("1.6e21")*a*a+B("3.1e18")*ten**(-p)
        assert b<a<tau
        if q:
            v=B("3.1e21")*(a+b/2)*b+B("1.1e24")/6*a**3+B("3.1e18")*ten**(-q)
            assert v<b
        else:v=b
        print("PASS simultaneous",p,q,"predictor",b.str(9),"error",v.str(9))
        a=v
    assert a<B("3e-1142") and B("2e8")*a<B("1e-1133")
iterate([(p,0) for p in (127,197,336,614,1168)])
iterate([(130,175),(300,480),(835,1168)])

