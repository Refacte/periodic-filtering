"""Scalar readout caps, coupled stationarity and exact sample counts for an information model."""
from flint import arb as B,ctx
if not __debug__:raise ValueError
ctx.dps=140
r=B(2)**-12
# The signed projection of the zero residual. Use the enlarged disks only on L.
tail=B(2)**-229*10**6
o=B('4e-66')+tail+B('1e-60')*B('1e-9')
assert B('1e6')*B('6e-83')/(B('.001')-B('6e-83'))<B('1e-69')
assert o<B('1.2e-63')
j=B('4e-66')+tail+B('1e-60')
cap=B('2e-55')
assert (77000000+B('4.008'))*o+88008*j<cap
print("PASS uniform bound on stripped scalar correction",cap.str(4))
# At Re epsilon >=.000012 the additional terminal change has a uniform position disk.
assert 3*B('1e-78')*B('1.5e10')<B('5e-68')
assert B('1e-9')+3*B('1e-78')*B('1.5e10')/B('.005')<B('2e-9')
for g,n in [(12,78),(45,824),(47,854),(50,897),(138,1864),(150,1979)]:
    a=B(g)/10**6-B('1.2e-8')
    h=B('.000150012')
    t=(-21000*a+32*h).exp()
    w=(h*t/(1-t)).sqrt()
    err=3*B('4.68e10')*B('2e8')*(w/B('.0259'))**2002
    assert err<B(10)**(-n),(g,err.str(6))
    assert 3*88008*err<B(10)**(6-n)
    print("PASS germ fold, micro",g,"J error",err.str(7),"position charge",(B('4.5e10')*err).str(6))
assert (B.pi()/8).cos()*150>138
# On the mesh disk use a fixed error allowance on the readout coefficient,
# reserving 1e-60 for substitution and using an outer multiplier of 1.2e674.
budget=B('9e-60')/B('1.2e674')
k=229
def check(p,R):
    eta=B(10)**-p
    noise=B('1.4e21')*eta
    u=noise/cap
    assert u<1
    # Lower bound over all radii via the exact minimizer of t+d.
    def best(n):
        a=(k*u/n)**(B(1)/(n+k))
        t=a**n
        d=u/a**k
        return a,t+d
    n=230
    while best(n)[1]*cap>=budget:n+=1
    a,v=best(n)
    old=best(n-1)[1]
    # If minimax error <= budget, t and d are both <= budget/cap.
    assert n==230 or cap*old>budget*(1+(budget/cap)**2)
    assert B('1.4e21')*eta/a**229+cap*a**n/(1-a**n)<budget
    # Rational rounding to a multiple of 10^-12 at the actual mesh.
    m=int((a*r*10**12+B('.5')).floor().unique_fmpz())
    z=B(m)/(r*10**12)
    total=noise/z**k+cap*z**n/(1-z**n)
    assert z<1 and total<budget
    print("PASS common tolerance",p,"N",n,"rho*1e12",m,"relative charge", (total/budget).str(9),"previous", (cap*old/budget).str(9) if n>230 else 'dimension obstruction')
    if R:
        N,x=R
        z=B(x)/r
        assert noise/z**k+cap*z**N/(1-z**N)<budget
for p,R in [(808,(3584,'.00015')),(850,None),(875,None),(940,None),(1000,None),(1117,None),(1250,None),(1450,None),(1550,None)]:check(p,R)
