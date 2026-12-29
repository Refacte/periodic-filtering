"""Outward error budgets, independent of measured data. See Scheme134.tex."""
from flint import arb as B,ctx
from math import factorial
ctx.prec=320
assert __debug__
r=B(59)/10**7
a=r*4096
D=B('.000885')
A=2*B.pi()**2
b=B(4503063779)
def fee(K,N,p,L):
    assert N>K
    disk=[('1.67','1.4e-45'),('1.22','2e-148'),('.977','2e-240')]
    if L==6751:
        g=B('.31')
        h=g/(4096-g)
        assert h<B('.00008') and h*(21000+32)<B.pi()
        s=B('.009752')
        assert max(h/B('.988'),h/(1-(-h*21000).exp()))<s*s
        cap=36*B('2e9')*88008*B('.085')/(1-g/(4096*D))*(s/B('.01554'))**4402
        assert cap<B('1e-874')
        print("fourth disk cap",cap.str(9))
        disk.append(('.31','1e-874'))
    elif L==4401:assert K==543
    else:assert (K,L)==(361,2351)
    assert a<min(B(g) for g,_ in disk)
    coeff=B('23900000000')+11500000+4
    costs=[]
    for k in range(270,K+1):
        W=A**k/(factorial(k-1)*b)
        vals=[W*4096**k*B(c)/(B(g)**k*((B(g)/a)**N-1)) for g,c in disk]
        mean=W/r**k*coeff*B(10)**(-p)
        # held terms bounded by sum |y_j|/4096^j<2, degree <=62
        held=W*4096**62*r**N/(1-r**N)
        assert held<B('1e-2000')
        if k==K:
            print('L K N',L,K,N,'alias terms',*[t.str(9) for t in vals])
            print('measurement',mean.str(9),'held',held.str(6))
        if costs:assert all(x>y for x,y in zip(vals+[mean],costs[-1],strict=True))
        costs.append(vals+[mean])
        assert sum(vals)+mean+held<B('2e-9' if p==1600 else ('1e-14' if L==6751 else '1e-21'))
    print('PASS all orders',270,K)
if __name__=='__main__':
    fee(361,489,1600,2351)
    fee(543,744,2320,4401)
    fee(543,744,2320,6751)
    print('PASS scalar budgets assuming the stationary estimates and individual residual limits')

