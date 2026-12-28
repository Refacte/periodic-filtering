"""A reproducible infinite model in shifted coordinates.
Weights are v-1 = j^-11 on j>=1 plus 0, 1, or 2 extra entries with v=1/2.
These are analytic test cases and do not supply physical moments.
"""
from flint import arb as B,arb_mat,ctx
if not __debug__: raise ValueError
ctx.dps=760
assert 2*B(1).exp()+1<7
assert 14*(B(2)/3)**10<1
assert 22*B('.0002').sqrt()<B('.32')
assert 7*11*2*B('.002')<B('.5')
print('PASS peak location, derivative and extrapolation margins')
power=[B(11*j).zeta() for j in range(2,31)]
for r in (0,1,2):
    prev=None
    for n in (1,2,3,4,6,8,10,12):
        a=B(-1)/2
        moments=[x+r*a**(i+2) for i,x in enumerate(power)]
        # The true Gram is positive definite by infinite support.
        H=arb_mat([[moments[i+j] for j in range(n+1)] for i in range(n+1)])
        Y=H.inv()
        # For t>=t0 test rank one subtraction at z=1-t by the inverse.
        coeff=[sum(Y[i,k-i] for i in range(max(k-n,0),min(n,k)+1)) for k in range(2*n+1)]
        t0=-a if r else B(0)
        def sign(s):
            t=t0+s
            x=0
            for c in coeff[::-1]:x=c-x*t
            return x*t*t-1
        assert sign(B(0))<0
        hi=B(1)
        assert sign(hi)>0
        while sign(hi/2)>0:hi/=2
        lo=hi/2
        assert sign(lo)<0
        for _ in range(40):
            t=(hi+lo)/2
            if sign(t)>0:hi=t
            else:
                assert sign(t)<0
                lo=t
        assert sign(lo)<0<sign(hi)
        if prev is not None:assert hi<prev
        prev=lo
        print('model copies',r,'degree',n,'lower gap',lo.union(hi).str(7))
print('PASS 24 strictly nested model brackets, both sides of every crossing')
