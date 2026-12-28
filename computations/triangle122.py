"""Direct binomial recurrence on the regular spatial coefficients."""
from nodes120 import B,C,ctx
def compose(be,h,v,W):
    L=len(v[0])
    ell=(be/(h*v[1][2]*64**3)).sqrt()
    assert abs(ell-B('1.5608'))<B('.01')
    scale=64*ell*W
    ratio=-W**2/h
    p=C(1)
    A,T=[C(0)]*(L+1),[C(0)]*(L+1)
    for i,(a,t) in enumerate(zip(*v),1):
        p*=scale
        u=p*a
        w=p*t
        A[i]+=u
        T[i]+=w
        step=ratio*(be*i-1)
        for k in range(1,(L-i)//2+1):
            r=step/k+ratio
            u*=r
            w*=r
            A[i+2*k]+=u
            T[i+2*k]+=w
    return A,T
