"""Check the four-coefficient residual test against the complete new intervals."""
import contextlib,io
from math import prod
from flint import arb as B,ctx
with contextlib.redirect_stdout(io.StringIO()):
    from slope132 import r,gamma,H,ball
with contextlib.redirect_stdout(io.StringIO()):
    import read132 as rd
ctx.dps=100
A=2*B.pi()**2
least=B(100)
for K in range(252,308,4):
    p={K-2:rd.z[K-2],K-1:rd.z[K-1]}
    x={}
    for i in range(K,min(K+4,308)):
        p[i]=ball(r(i))*p[i-2]
        c=1+(2*rd.cut.K/rd.cut.b if i%2==1 else 0)
        f=c*(rd.z[i]-p[i])
        x[i]=(f-sum(H[j]*A**j/prod(range(i-j,i))*x[i-j] for j in range(1,i-K+1)))/H[0]
        diff=x[i]-ball(gamma(K,i))*x.get(i-2,0)
        assert x[i]>0 and diff>0,(K,i,diff)
        least=min(least,diff.lower())
        if i>=300:print('slot',i,'margin above',diff.lower().str(10))
assert least>B('.11096')
print('PASS all strips aligned at 252 through 307, margin at least',least.str(10))

# Compare with all old readings, then test the limit of changing a subset of fees.
import re
from pathlib import Path as P
from sample132 import interval,Q
from math import factorial
from evidence129 import price
hits=0
for x in P('read131.log').read_text().splitlines():
    if re.match('^[0-9]+ center',x):
        a,b=re.findall(r'\[[^\]]+\]',x)[-2:]
        assert rd.X[int(x.split()[0])].overlaps(ball(interval(a)[0]).union(ball(interval(b)[1])))
        hits+=1
assert hits==52
print('PASS overlap with all 52 preceding signed enclosures')
assert rd.A>B('19.739208') and rd.d<4503063781
amp=Q(19739208*10**6,6381510)**308/(factorial(305)*226*227*4503063781)
cost=sorted((price(x)*(1 if i==0 else 2)*amp/429,i) for i,x in rd.data.items())
assert len(cost)==215 and cost[0][0]>Q('4.9337') and sum(x[0] for x in cost[:4])>Q('20.432')
assert rd.center<B('20.118') and rd.gate>B('19.146')
print('PASS with fixed center, at least 212 prices must change for sign and 215 for a free step')
