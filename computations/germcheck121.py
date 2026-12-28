"""Scalar enclosure tests for the complex germ and smaller complete circles."""
from flint import arb as B, ctx
if not __debug__:raise RuntimeError
ctx.dps=95
M=21000
J=2450
r=B(1)/4096
G=B('4.68e10')
R=B('.00015')
H=B('.000150012')
tail=B('1.2e-8')
assert R**2/(2*(1-R))<tail and R+R**2/(2*(1-R))<H and R-tail>B('.000149')
x=B('.000006')-tail
c=B('.12')
assert M*x-32*H>c
# Principal logs of 1-exp(-hv) and h on the positive half-plane.
assert (1-(-c).exp())/H>1
assert 3+2*((B(2)/x).log()**2+B.pi()**2).sqrt()<30
assert 2*H/(c.exp()-1)<B('.003')
R0=B('.00082')
d=(-2*(1-R0).log()+2*H)/(1-2*H)
U=1+d
assert d<B('.002')
W0=B('.02375')
assert (H+W0**2)*U*(H*U).exp()<R0
assert (H+W0**2)*2/(1-R0)/(1-2*H)*(H*U).exp()<B('.002')
assert (1+B('2.4')*W0**2+B('1.75')*r+B('.05')/J)<B('1.002')
assert W0/(1-R0).sqrt()<B('.024')
assert 4*B('.15')*(W0/B('.026'))**642<B('1e-20')
assert 100/(1-W0/B('.0259'))<B('2e5')
gain=B('1.002')
k=gain*(-1001*(x-H*B('.002'))).exp()
assert k<B('.997') and B('4e5')+k*B('2e8')<B('2e8')
print('PASS disk, time, shift and weighted contraction',k.str(8))
# j between M and 40200, real part of mesh between 6e-6 and 12e-6.
edge=B('.000020')
assert ((B('.000012')+tail)**2+edge**2).sqrt()/(c.exp()-1)<W0**2
lo=M*edge-32*H
hi=40232*H
assert lo>B('.415') and hi<B('6.036') and hi<2*B.pi()
assert (B('.415')/2).sin()>B('.12') and (B('6.036')/2).sin()>B('.12')
den=((c.exp()-1)**2+4*c.exp()*B('.12')**2).sqrt()
assert H/den<W0**2
print('PASS intervening phase bound',lo.str(8),hi.str(8),(H/den).sqrt().str(8))
for g,n,limit in [(6,40200,38),(12,M,78),(45,M,824),(47,M,854),(50,M,897),(150,M,1979)]:
    t=(-n*(B(g)/10**6-tail)+32*H).exp()
    W=(H*t/(1-t)).sqrt()
    assert W<W0
    z=W0 if n!=M else W
    base=(z/B('.0259'))**2002
    # At j=M there is only the chart correction. Otherwise include the finite bridge.
    err=(B('2e8') if n==M else B('4e8')*gain**(n-M))*base
    assert G*err<B('1e-12')
    assert 3*G*err<B(10)**(-limit)
    print('PASS arc',g,'micro, radius',z.str(9),'physical charge',(3*G*err).str(7))
print('PASS finite-bridge error and framed tube')
CF=B('.501')*B('1.2e674')*B('2e8')
cut=B('7.33e-744')
for N,rad,p,L in [(480,'.0000068',1117,1999),(512,'.0000085',1095,1971),
                  (576,'.000012',1062,1939),(640,'.0000165',1030,1917),
                  (768,'.000025',989,1903)]:
    a=B(rad)
    u=(M+32)*a/(4*(1-a))
    C=(u/u.tan()).sqrt()
    W=(2-C+u/C)/B(M-32).sqrt()
    delta=B(10)**(-p)
    omitted=B('.131')*(W/B('.026'))**(L+1)
    assert omitted<delta/2 and L<2001 and W<B('.0082')
    cost=sum((r/a)**i for i in range(230))
    q=(a/r)**N
    e=3*G*(4+2*(M-J))*delta
    frame=4*(e*cost+230*B('.054')*q/(1-q))
    total=CF*(cut+frame)
    assert e<B('1e-12') and total<B('1e-59')
    print('PASS scalar rule',N,rad,p,L,'W',W.str(8),'tail',(omitted/delta).str(6),'readout',total.str(7))
