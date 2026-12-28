"""Independent finite evaluation of Theorem 168 and extended chart tests.
Run in an edition root with Python, assertions and python-flint 0.9.0.
Uses the certified intervals of the endpoint and ten-jet computations."""
from flint import arb as B,ctx
from pathlib import Path
from math import factorial
import re
if not __debug__:raise RuntimeError
ctx.prec=305
D,N=227*226,2048
q=B('0.041')
logq=q.log()
E=B(1).exp()
pi=B.pi()
A=2*pi*pi
rad=B('.202895118378028313')
def pairs(line):
    a,b=[B(v) for v in re.findall(r'\[[^\]]*\]',line)]
    return a,b
K,L=pairs(next(s for s in Path('endpoint111.log').read_text().splitlines() if s.startswith('PASS physical log constants')))
b=L-K
rows=[s for s in Path('multi115.log').read_text().splitlines() if s.startswith('J ')]
assert [int(s.split()[1]) for s in rows]==list(range(11))
co=[pairs(s) for s in rows[1:]]
assert K>241 and 4503063780<b<4503063781
dh=B('.0000485')
tmax=(1+dh).log()
assert tmax<dh and tmax*2053<1
assert 2*K/b>B('1e-7') and (1-B('3e-9'))*(1+2*K/b)>1
assert (1-B('3e-9'))/E>B(1)/3
assert 1-tmax**2/(2*(1-tmax))>1-B('3e-9')
assert (1+8*q/(1-27*q/8))*(1+dh)**(2*N+3)<2
def C(a):return (a+1)*(a+2)
amp=[]
for parity in (0,1):
    u=[A**k*((-1)**(k+1)*l+(-1)**(parity+1)*r)/(b*pi) for k,(l,r) in enumerate(co,1)]
    assert all(v>0 for v in u)
    amp.append(u)
def jump(a):
    v=1
    x=B(0)
    for k,z in enumerate(amp[a%2]):
        v*=a+2-k
        x+=z/v
    return x
def gamma(a):
    k=a+3
    return B('.0485')*C(a)*A**k/(b*D*factorial(k-1)*rad**(k+1)*(k+1)*B(k+1).sqrt())
assert gamma(500)<B('1e-95') and A/rad<98
assert jump(N)<1 and jump(N+1)<1
# sum of aliases for the ten reciprocal terms, bounded after index 12
M=12
assert q*(1+B(1)/(M+1))**2 < B('.05')
def base(j):
    sig=1 if j==225 else -1
    geom=gamma(j) if j<500 else B(0,'1e-95')
    head=(1+(2*K/b if j%2==0 else 0)+jump(j))*C(j)/D-geom
    assert -sig*head>0
    c=sum(q**l*C(j+l*N)*jump(j+l*N) for l in range(1,M+1))/D
    tail=q**(M+1)*C(j+(M+1)*N)/(D*B('.95'))
    return -sig*(head+c)+B(0,(tail+B('1e-95')).upper())
# Exact Newton sum for the squared row rather than truncated exponential summation.
def row(j,delta):
    t=(1+delta).log()
    v=q**2*(-2*N*t).exp()
    a=[(C(j+N*l)*(j+N*l+3))**2 for l in range(1,8)]
    x=B(0)
    for h in range(7):
        x+=a[0]*(v/(1-v))**(h+1)
        a=[b-a for a,b in zip(a,a[1:])]
    return t*(-(j+3)*t).exp()*x.sqrt()/D
def margin(j,d):
    return (logq*j/N).exp()*(base(j)-E*row(j,d))
if __name__=='__main__':
    for d in ['.0000484','.0000485']:
        print('cap',d,margin(2047,B(d)).str(18))
    x=min(margin(j,dh).lower() for j in range(225,2047))
    print('other rows',x.str(15))
    assert x>B('4.3428693')
    left=margin(2047,B('.000048421184'))-B('4.34')
    right=margin(2047,B('.000048421186'))-B('4.34')
    assert left>B('3e-9') and right<B('-2e-9')
    print('PASS critical width .000048421184 to .000048421186')
    import sys
    sys.path.insert(0,str(Path.cwd()))
    from wide118 import inputs,seed,low,chart
    inputs()
    z=seed()
    # Explicitly rerun the original signed recurrence at each new radius.
    for D0,s0,M0,bound in [
      ('.005','.0356',1001,'.20'),
      ('.004','.0338',1201,'.20'),
      ('.0033','.0313',1501,'.20'),
      ('.0025','.0278',2001,'.20')]:
        u=chart(D0,s0,M0,low(z,D0))
        assert u<B(bound),(D0,s0,M0,u)
        print('PASS mesh',D0,'spatial',s0,'degree',M0,'sum below',bound,u.str(9),flush=True)
