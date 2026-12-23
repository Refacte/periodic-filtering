"""Exact certificates of infinitely many disconnected gain intervals, rates 10 and 1.
Run python -B -S islands86.py. Only integer and Fraction comparisons are trusted.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import exp

def require(condition):
    if not condition:
        raise ArithmeticError("inconclusive interval")

@lru_cache(None)
def ex(x):
    # End after an odd and an even Taylor polynomial for exp(-x).
    require(0 <= x <= 10)
    t = F(1)
    b = t
    for k in range(1, 91):
        t *= -F(x)/k
        b += t
    return b-t,b

def weight1(c,k):
    # The slow fraction of the positive primitive at knot M+k.
    lo,hi = ex(9)
    if k>=0:
        return c/(c+hi**k), c/(c+lo**k)
    return c*lo**(-k)/(1+c*lo**(-k)), c*hi**(-k)/(1+c*hi**(-k))

ETA=F(1,10**8)
def weight(c,k):
    return weight1(c*(1-ETA),k)[0],weight1(c*(1+ETA),k)[1]

def proposal(x,y,w):
    # Only guesses. A sign check below certifies each bracket.
    x,y,w = map(float,(x,y,w))
    h = (1-x)-(1-y)*((1-w)*exp(-10)+w*exp(-1))
    def neg(t):
        return h*t+(1-w)*exp(-10*t)+w*exp(-t) < 1-x
    l,r = 0.,1.
    for _ in range(52):
        t=(l+r)/2
        if h < 10*(1-w)*exp(-10*t)+w*exp(-t):
            l=t
        else:
            r=t
    a,b,c,d=0.,(l+r)/2,(l+r)/2,1.
    for _ in range(52):
        t=(a+b)/2
        if neg(t):
            b=t
        else:
            a=t
        t=(c+d)/2
        if neg(t):
            c=t
        else:
            d=t
    return F(round(b*10**12),10**12), F(round(c*10**12),10**12)

def hats(x,y,W,outer):
    # Enclose both roots of the strictly convex cell, possibly at an endpoint.
    require(x<1 and y<1)
    def prove(t,sign):
        require(0<t<1)
        def mode(b):
            return ex(b*t)[0 if sign==1 else 1] - (1-t)*(1-x) - t*(1-y)*ex(b)[1 if sign==1 else 0]
        fast,slow=mode(10),mode(1)
        for w in W:
            require(sign*((1-w)*fast+w*slow)>0)
    a,b=proposal(x,y,W[0])
    e=F(3,10**9)
    l,r=(a+e if x>0 else F(0)),(b-e if y>0 else F(1))
    require(0<=l<r<=1)
    if x>0:
        prove(l,-1)
        prove(a-e,1)
    if y>0:
        prove(r,-1)
        prove(b+e,1)
    if outer:
        l,r=(a-e if x>0 else F(0)),(b+e if y>0 else F(1))
    return (r-l)*(2-l-r),(r-l)*(r+l)

def face(left,center,right,wleft,wright):
    margins=[]
    for i in (0,1):
        h=hats(left[1-i],center[i],wleft,i)[1]
        k=hats(center[i],right[1-i],wright,i)[0]
        margin=(1-2*i)*(h+k-1)
        require(margin>F(9,10**7))
        margins.append(margin)
    return min(margins)

BAD='''
00101862781874 09858117255357
99936881152016 99940611005679
02060287558870 03923128122106
99939762939025 99940358137858
02168978971708 02435144008272
99940203022297 99940333864298
02179170916459 02236572506280
86903944023116 88375157408365
-01213756090171 -01077927381492
11823032909211 11879327934814
06947586191827 07070683996515
09365226539040 10171894994062
05941444850283 09614536998603
'''
GOOD='''
00101862780003 09858117222252
99935778760598 99939531606396
01816535892898 03479329422077
20835224757609 20874504563576
01245744860224 01263752128823
11442908675179 11481765019072
07198624005709 07315365769922
09260601986078 10055197463942
05973222860748 09684898663370
'''

H=(F('0.999286'),F('0.99948'))
L=(F(0),F('0.1'))
U=(F(0),F('0.22'))
HEAD=(F(0),F(1,10**12))
TAIL=(1-F(1,10**18),F(1))

def interface(c,m,data):
    I={m-1:H,6:U}
    for j,line in enumerate(data.strip().splitlines(),m):
        a,b=(F(int(x),10**14) for x in line.split())
        require(a<b)
        I[j]=a,b
    require(j==5 and L[0]<=I[m][0] and I[m][1]<=L[1])
    require(U[0]<=I[5][0] and I[5][1]<=U[1])
    require(weight(c,m-1)[1]<HEAD[1] and weight(c,5)[0]>TAIL[0])
    for j in range(m,6):
        face(I[j-1],I[j],I[j+1],weight(c,j-1),weight(c,j))
        if j==1 and c==F(1,2):
            require(I[j][1]<0)
        else:
            require(I[j][0]>0)
    if c==F(1,2):
        # Upper bound for beta_(M+1) divided by the positive primitive at M.
        def ratio(j,i):
            d=c*(1+(2*i-1)*ETA)
            return (ex(10)[i]**j+d*ex(1)[i]**j)/(1+d)
        up=1-I[0][0]-2*ratio(1,0)*(1-I[1][1])+ratio(2,1)*(1-I[2][0])
        require(up < -F(77,1000))
        print('PASS c=(1/2)(1 +/- 1e-8), tap M+1 below -0.077 times primitive at M, all others positive')
    else:
        print('PASS c=1000(1 +/- 1e-8), all taps strictly positive')

if __name__=='__main__':
    face(H,L,H,HEAD,HEAD)
    face(L,H,L,HEAD,HEAD)
    face(U,U,U,TAIL,TAIL)
    print('PASS repeating prefix and infinite tail')
    interface(F(1,2),-7,BAD)
    interface(F(1000),-3,GOOD)
    print('PASS all 50 signed face tests with margin above 0.0000009')
