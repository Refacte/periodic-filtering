"""Additional checks. Run with a path to the article's Notes directory."""
import sys
from fractions import Fraction as Q
from math import isqrt
assert __debug__
sys.path.insert(0,sys.argv[1])
from Binary import binary
from fifth import k_bound,pi_bounds,tangent_bounds
from endpoint import shift,bracket

# Independent directed propagation for the equalizer shooting map.
# A negative upper radicand means the trial lies strictly below the root.
def side(n,p,v,bits=448):
    S=1<<bits
    a=b=0
    for j in range(1,n):
        h,l=[(v*S*S-(1-p)*x*x)/p for x in (a,b)]
        if h<0:return -1
        if l<0:return 0
        a,b=S-isqrt(h.numerator//h.denominator)-1,S-isqrt(l.numerator//l.denominator)
        if not 0<=a<=b<=S:return 0
    return 1 if b<S else 0

tests=0
for den in [3,17,99991,10000019]:
    for p in (Q(1,den),Q(den-1,den)):
        for n in (3,4,5,10,17,32,63,64,65,127,128,129):
            lo,hi=binary(n,p,bits=224)
            e=Q(1,2**130)
            assert e<lo<=hi<p*(1-p)-e
            assert side(n,p,lo-e)==-1 and side(n,p,hi+e)==1
            tests+=1
print('PASS',tests,'directed shooting tests against risk brackets enlarged by 2^-130')
k,K=k_bound()
pi,Pi=pi_bounds()
d,D=shift()
for n in (31,32,63,64,127,128,255,256,511,512,1023,1024):
    lo,hi= binary(n,Q(1,2),bits=171)
    a,b,_=bracket(n,bits=142)
    assert a<=1-2*lo and 1-2*hi<=b
    l,h=n+1+d,n+1+D
    left,right=tangent_bounds(pi/h)[0],tangent_bounds(Pi/l)[1]
    raw=(a-Q(1,2)-right**2/2)*l**5
    top=(b-Q(1,2)-left**2/2)*h**5
    low=(raw-K*Pi**4)*l*l
    high=(top-k*pi**4)*h*h
    assert 0<raw<=top and 0<low<=high
    def out(a,b,m):
        return (a*10**m).__floor__(),(b*10**m).__ceil__()
    print(n,'R5 x 10^6',*out(raw,top,6),'R7 x 10^3',*out(low,high,3))
print('PASS 12 independent comparisons of the fair rule with the moment problem')
