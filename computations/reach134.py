"""Sharpen a fixed terminal calculation without changing any sampled equations."""
from compact134 import w,B,ctx,grouped,cert,getsource,sha256,Path
from math import factorial
assert __debug__
w.inputs()
seed=getsource(w.seed)
assert seed.count('1e34')==2
# Larger analytic envelope on .027. The actual W for each degree is used.
s=dict(vars(w));exec(seed.replace('1e34','1e65'),s)
a=s['seed'](65,144)
C=grouped(a,2351,'.00264','.03078')
assert C<B('.218')
# Retain the tube checks and recompute every exact price with K=369.
from compact134 import __dict__ as mod
src=getsource(cert)
assert src.count('if K==361:')==1
src=src[:src.index('            if K==361:')]+"""
            assert K==369 and exact<B('5e-6') and exact*X<B('1.4e-5')
            if k==K:print('terminal',k,exact.str(12),(exact*X).str(12))
"""
src=src.replace('if K==361 else','if K==369 else')
# The old chart change was budgeted for .03004. Price the new comparison from scratch.
ns=mod.copy();exec(src,ns)
ns['cert']((2351,369,'.00264','.03078','.218','.221','.03076','.26',500,'1e-556'))
# Use the original 45-slot input for the auxiliary disk. Its job is different.
ctx.prec=224
small=grouped(w.seed(),917,'.00625','.0364')
assert small<B('.185')
import contextlib,io
raw=Path('alias133.py').read_bytes()
assert sha256(raw).hexdigest()=='3441a9ad9e0ced0b11f7b1820cde545893cc6c3db5b37af5650aeea7d417360b'
s=raw.decode().split('# Round caps')[0]
assert s.count('**871')==3
ns={}
with contextlib.redirect_stdout(io.StringIO()):
    exec(s.replace('**871','**918'),ns)
mid=ns['midprice'];small=ns['shortprice']
print('917 auxiliary',mid.str(9),small.str(9))
assert mid<B('1e-155') and small+B('1e-556')<B('2e-240')
print('PASS changed disks for the same degree-2351 finite problem')
ctx.prec=290
r=B(59)/10**7
for k in range(270,371):
    W=(2*B.pi()**2)**k/(factorial(k-1)*B(4503063779))
    aliases=W*4096**k*sum(B(c)/(B(g)**k*((B(g)/(4096*r))**489-1)) for g,c in [('1.67','1.4e-45'),('1.22','1e-155'),('.977','2e-240')])
    price=W/r**k*B('1e-1614')
    if k<=369:assert aliases<B('3.085e-5') and price<B('.006096') and W*4096**62*r**489/(1-r)<B('1e-2000')
    if k>=368:print('slot',k,'alias',aliases.str(9),'amplified 1e-1614',price.str(9))
print('PASS price bounds through 369 assuming mean below 1e-1614')

