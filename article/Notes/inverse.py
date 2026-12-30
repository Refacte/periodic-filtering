"""Certified inverse for the quadratic escape rate. Integer and rational arithmetic.
inverse(R,N,b) returns l,u,e such that V=G^-1(R*2^-N) lies in 2^e [l,u].
The exponent stays separate. See Inverse.pdf. Python 3.10+, no dependencies.
"""
from fractions import Fraction as Q
from math import isqrt, ceil

def _exp(a,D):
    # An upper bound for exp(a), with multiplicative error at most 1+8*2^-D.
    H=1<<D
    A=ceil(a*H)
    K=max(D,8*ceil(Q(A,H)))
    z=H
    for j in range(K,0,-1):
        z=H-((-A*z)//(j*H))
    return Q(z+1,H)

def _logtwo(p):
    # 2 atanh(1/3), positive terms. The tail is below one grid step.
    s=sum(Q(2,(2*j+1)*3**(2*j+1)) for j in range(p))
    h=1<<p
    return Q(s*h//1,h),Q(s*h//1+2,h)

def _jump(X,V,P,s,m):
    # F_t^s(x) through degree m at t=1, rounded down after exact evaluation.
    # C_i(s) = 2^i H^(i+1) [t^i] F_t^s(x). The degree in s is <= i.
    H=1<<P
    c=[X]+[0]*m
    vals=[]
    for j in range(m+1):
        a=0
        for q in c:
            a=(a<<(P+1))+q
        vals.append(a)
        if j==m:break
        for i in range(m,0,-1):
            v=sum(c[k]*c[i-1-k] for k in range(i//2))
            c[i]+=2*v+(c[i//2]**2 if i%2 else 0)+(V*H if i==1 else 0)
    ans=0
    choose=1
    for j in range(m+1):
        ans+=vals[0]*choose
        vals=[b-a for a,b in zip(vals,vals[1:])]
        choose=choose*(s-j)//(j+1)
    return ans>>(m*(P+1))

def _test(V,P,s,cut,mode,stats):
    H=1<<P
    X=-H
    if V<=6:return False
    # s is the number of remaining iterations. Upper guard in y units.
    root=isqrt(V*H-1)+1
    while s:
        R=max(root,abs(X))
        k=5 if mode=='auto' else 3
        l=min(s,H//((4<<k)*R))
        if mode=='plain' or l<2 or (mode=='auto' and l<=P**2):
            X+=(X*X+V*H)>>(P+1)
            s-=1
            if stats is not None:stats[0]+=1
        else:
            # The tail beyond degree m is <= one grid step.
            m=(R.bit_length()+k-1)//k
            X=_jump(X,V,P,l,m)-1
            s-=l
            if stats is not None:stats[1]+=1
        if X+H>=cut:return True
    return False

def _phase(R,N,b):
    # Mj is the integer for which 1 <= T*2^Mj < 2. No huge shifts.
    k=R.denominator.bit_length()-R.numerator.bit_length()
    if (R*(1<<k) if k>=0 else R/(1<<(-k)))<1:k+=1
    Mj=N+k
    if Mj<(64<<b):return None
    D=b+16
    H=1<<D
    p=4*sum(Q((-1)**j,(2*j+1)*u**(2*j+1)) for u in (2,3) for j in range(D))
    pi0=int(p*H)
    return (Q(2*(pi0-1),H*(Mj+8))**2,Q(2*(pi0+2),H*(Mj-7))**2,0)

def inverse(R,N,b,mode='auto',stats=None):
    """Exact R>0, integers N>=0 and b>=1, width u/l-1 <= 2^-b.
    mode='fast' uses the phase shortcut first, then interpolates whenever a nontrivial jump fits.
    'auto' (default) treats short jumps by single steps. 'plain' is linear in N.
    Optional stats is a mutable pair [single steps, interpolated blocks].
    An optional third entry counts bisection trials.
    """
    if not isinstance(R,(int,Q)) or R<=0 or not isinstance(N,int) or N<0 or not isinstance(b,int) or b<1:
        raise ValueError('positive rational R, integer N>=0 and integer b>=1 required')
    if mode not in ('auto','fast','plain'):raise ValueError('unknown mode')
    R=Q(R)
    if mode!='plain':
        shortcut=_phase(R,N,b)
        if shortcut is not None:return shortcut
    D=b+16
    d=Q(1,1<<D)
    s=N+D.bit_length()+R.denominator.bit_length()-R.numerator.bit_length()
    s=max(1,s)
    def scaled(j):
        k=j-N
        return R*(1<<k) if k>=0 else R/(1<<(-k))
    while scaled(s)<D:s+=1
    while s>1 and scaled(s-1)>=D:s-=1
    a=scaled(s)
    if s==1:
        # a=2T. Avoid constructing exp(a) when T is large.
        p=D+ceil(a).bit_length()+5
        L,U=_logtwo(p)
        e=a//U
        top=4*_exp(a-e*L,D)
        return top/(1+16*d)-5*Q(1,1<<min(e,D)),top,e
    P=D+2*(s+2).bit_length()
    H=1<<P
    cut=ceil(2*_exp(a,D)*H)
    lo=0
    hi=H<<(2+2*ceil(scaled(1) if s<=D.bit_length()+2 else Q(1)))
    while hi-lo>1:
        if stats is not None and len(stats)>2:stats[2]+=1
        mid=(lo+hi)//2
        if _test(mid,P,s,cut,mode,stats):hi=mid
        else:lo=mid
    return Q(lo-6,H)/(1+128*d),Q(hi,H),0

def _input(p,n,b):
    if not isinstance(p,(Q,int)) or not 0<p<=Q(1,2) or not isinstance(n,int) or n<2 or not isinstance(b,int) or b<1:
        raise ValueError('use positive exact p<=1/2 and integer n>=2, b>=1')
    p=Q(p)
    L=p.denominator.bit_length()
    c=b+16+L.bit_length()
    H=1<<c
    a=p.denominator.bit_length()-p.numerator.bit_length()
    if p*(1<<a)>1:a-=1
    y=1/(p*(1<<a))
    t=(y-1)/(y+1)
    ll,uu=_logtwo(c)
    A=a*ll+Q(sum(2*t**(2*j+1)/(2*j+1) for j in range(c))*H//1,H)
    if A<Q(1599,100):raise ValueError('requires log(1/p)>=16')
    # A is a lower approximation. In a tie we may retain one fewer term.
    h=min(n-2,(int(A)//4).bit_length()-1)
    B=A-2*uu
    r=Q(isqrt((p*H*H)//1),H)
    for j in range(h):
        B-=(1<<j)*r
        r=Q(isqrt((2*p*r*H*H)//1),H)
    return B,h

def physical(p,n,b,mode='auto'):
    """Under log(1/p)>=16 enclose (pq-t_n)/p^2 at every length.
    Returns l,u,e,h. The gap divided by p^2 lies in 2^e [l,u].
    h may be the smaller of two admissible cutoffs near a transition.
    Log width at most 160p + 2^-b, including surrogate error.
    """
    B,h=_input(p,n,b)
    l,u,e=inverse(B,n-1,b+4,mode)
    factor=_exp(80*p+Q(1,1<<(b+8)),b+16)
    return l/factor,u*factor,e,h
