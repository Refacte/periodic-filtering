"""Rational finite endpoint and fair-bit checks. Only the display uses floats."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("enable assertions")


def bracket(n, w=None, bits=128):
    """w=None denotes a fixed origin. Shoot on a dyadic grid, then use tangents."""
    assert n >= (2 if w is None else 1) and (w is None or w > 0)
    S = 1 << bits
    D = S*S

    def shoot(m):
        # b_j approximates a_{j-1}/(a_{j-1}+a_j), multiplied by S.
        # The approximate shooting step alone certifies nothing.
        if w is None:
            b = [0, 0]
        else:
            h = D//2 - (w.numerator*m*S)//w.denominator
            if h < 0:
                return None
            b = [0, S-isqrt(h)]
        for j in range(1, n):
            h = D - m*S - b[j]**2
            if h < 0:
                return None
            b.append(S-isqrt(h))
        return b

    lo, hi = 0, S + 1 if w is None else D//(2*S*w) + 1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if shoot(mid) is None:
            hi = mid
        else:
            lo = mid
    b = shoot(lo)
    b[n] = S
    assert all(0 < b[j] < S for j in range(2 if w is None else 1, n))

    # Tangents to I(x,y) at the ratio x/(x+y)=b/S have slopes
    # 1/2-(1-b/S)^2 and 1/2-(b/S)^2. Their row sum minorizes the
    # objective and is attained simultaneously by the matching ratios.
    slopes = [D-b[j]**2-(S-b[j+1])**2 for j in range(1, n)]
    if w is not None:
        slopes.append(Q(D//2-(S-b[1])**2)/w)
    lower, upper = Q(min(slopes), D), Q(max(slopes), D)
    assert lower > 0 and upper-lower < Q(1, 1 << 56)
    return lower, upper, [Q(x,S) for x in b]


def fair_bit(n):
    lo, hi, b = bracket(n)
    a = [0, Q(1)]
    for j in range(2, n):
        a.append(a[-1]*(1-b[j])/b[j])
    a.append(0)
    mass = sum(a)
    a = [t/mass for t in a]
    # Direct posterior means and frequentist risks, including both ends.
    mean = [0]+[((j-1)*a[j-1]+j*a[j])/(a[j-1]+a[j]) for j in range(1,n+1)]
    assert all(mean[j] == j-b[j] for j in range(1,n+1))
    risk = [((mean[j]-j)**2+(mean[j+1]-j)**2)/2 for j in range(1,n)]
    bayes = sum(a[j]*risk[j-1] for j in range(1,n))
    cost = sum((x*x+y*y)/(2*(x+y)) for x,y in zip(a,a[1:]))
    assert lo <= cost == 1-2*bayes <= hi
    assert (1-hi)/2 <= bayes <= max(risk) == (1-lo)/2


def shift(m=65536,bits=192):
    """Outward enclosure for d. Scale h by S and accumulate in units 1/S."""
    S=1<<bits
    lo=hi=S//2
    L=R=S
    def step(h):
        return isqrt(S*S//2-(S//2-h)**2)-S//2
    for i in range(m):
        a,b=step(lo),step(hi)+1
        x,y=max(0,lo-b),hi-a
        assert 0<=a<=b<hi and y<S
        L+=(2*x*x)//(S-x)
        R+=(2*y*y)//(S-y)+1
        lo,hi=a,b
    h=Q(hi,S)
    return Q(L,S),Q(R,S)+4*h**3/(1-2*h*h)


def main():
    lower,upper=shift()
    assert Q('1.2553364172061501')<lower<=upper<Q('1.2553364172061520')
    print('PASS critical constant between 1.2553364172061501 and 1.2553364172061520')
    # Independent finite diagnostics of the two corrections.
    for n in (128,256,512,1024,2048,4096):
        a,b,_=bracket(n)
        x,y,_=bracket(n,Q(1,2)+Q(1,n))
        d=float(lower)
        corr=n**3*(x+y-1)/2
        # Compute the small residual using a series at the rational angle.
        t=Q('3.141592653589793238462643383279502884197')/(n+1+lower)
        rem=n**5*(a+b-1-t**2-Q(2,3)*t**4)/2
        print('diagnostic',n,'critical',float(corr),'fixed fifth order',float(rem))
        assert abs(float(corr)+.75*(1+d))<.05 and abs(rem)<1000

    for n, w, value in [(2,None,1), (3,None,Q(3,4)), (1,Q(1),Q(1,2)),
                        (2,Q(1),Q(7,16)), (1,Q(1,4),2)]:
        lo, hi, _ = bracket(n,w)
        assert lo <= value <= hi
    for n in (2,3,4,5,8,13,21,32,64):
        fair_bit(n)
    print("Finite minimax witnesses checked at nine lengths")

    # These are finite diagnostics, not a proof of the asymptotic laws.
    print("n^2 (lambda-1/2) at n=512, 1024, 2048, 4096 and four-point extrapolation")
    for label, weight in [("D",lambda n: None), ("w=1/4",lambda n: Q(1,4))] + [
            ("sigma="+str(s),lambda n,s=s: Q(1,2)+Q(s,n)) for s in (-1,0,1,2)]:
        vals = []
        for n in (512,1024,2048,4096):
            lo,hi,_ = bracket(n, weight(n))
            assert n*n*(hi-lo) < Q(1,10**12)
            vals.append(n*n*(lo+hi-1)/2)
        fit = vals
        for k in (2,4,8):
            fit = [(k*y-x)/(k-1) for x,y in zip(fit,fit[1:])]
        print(label, *(f"{float(x):.9f}" for x in vals+fit))
    # The geometric limit at w=7/8 has r=1/2 and lambda_inf=4/9.
    print("2^n (lambda-4/9) at w=7/8")
    for n in (8,16,32,64,128):
        lo,hi,_ = bracket(n,Q(7,8),2*n+100)
        L,H = (lo-Q(4,9))*(1<<n), (hi-Q(4,9))*(1<<n)
        assert 0 < L <= H < 1 and H-L < Q(1,10**12)
        print(n, f"{float((L+H)/2):.12f}")
    print("(lambda-r)/r^n at w=1 and r=sqrt(2)-1")
    for n in (8,16,32,64,128):
        lo,hi,_ = bracket(n,Q(1),3*n+100)
        S = 1 << (2*n+100)
        r = Q(isqrt(2*S*S),S)-1
        R = r+Q(1,S)
        L,H = (lo-R)/R**n, (hi-r)/r**n
        assert 0 < L <= H < 1 and H-L < Q(1,10**12)
        print(n, f"{float((L+H)/2):.12f}")
    print("PASS")


if __name__ == "__main__":
    main()
