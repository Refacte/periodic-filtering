"""Independent rational scale checks for DistantReview125.md.
The local analytic inputs, exact chart identities and contour construction
are external. The auxiliary variables p, s below are only lower bounds.
"""
from fractions import Fraction as Q
from math import factorial
if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

p = 2**1024  # P >= p, S = P^30000
s = 2**1024  # S >= s. Large exponents are checked symbolically.
c = Q(1,2**12)
r = Q(1,2**18)
nu = Q(1,2**90)
d = Q(1,2**116)
delta = Q(1,2**235)
a = 20
E0 = 2**234  # 1/e0
Jrate = 2**13*a
assert 1000*Q(1,10**24)*10**8 < Q(1,2)
assert (1+Q(1,52))**3 < Q('1.04')**2
assert Q(4,10**25)*26*6*Q(25,26)**30*(106+Q(104*2,55)) < Q(1,10**20)
assert (Q(8,10**20)+Q('.26')*Q(1,10**19))/(1-Q('.26')) < Q('1.44e-19')
assert 3+Q('.02')*4<4 and Q(1,6)+Q('.02')<Q(1,4)
# 10 S^3 P^10 S^-4 = 10 P^-29990
assert 10*10**20 < p and 30000>10
assert 4*10**10 * 10**19 < s**2
assert 10*2**101 < p and 101+1 < 300 # disk to site one
assert Q(401,100)-5 < -Q(20,100) # delayed data vs Q^-20
assert 300*20 < 30000 and 2*10 < p
assert Q(401,100)*30000+2*300+3+1 < 5*30000
# Critical exit bound. For S >= 1024, 2^S > 4*S^8 by successive ratios.
assert 2**1024 > 4*1024**8 and Q(1025,1024)**8<2
assert Q(16,3)*4*125**30 < Q(s,4) and 30-8>=1
assert Q(16,3)*4<p and 30000>10+1
print('PASS critical transport, larger seed disks and separated fold solve')

# Seed state split at i0 < 2 S^2. 2P^104 exp(-i0) < 1/(8 S^5).
assert 2**1024 > 16*1024**6 and Q(1025,1024)**6<2 and 104<30000
assert 16*2*2*c*8<p and 2-9+5==-2 and 2*30000>1+1
assert 2**55 < s and 2**73 < s and 12-1>9
# Matching at +S and -S for |h|<=c S^-9. Each nontransverse term < S^-6/2.
assert 8*20**61<p and 1+61+1<(Q(61,2)-6)*30000
assert 4*c<p and 1+1<(9-2-6)*30000
assert 2*10**8*100*(10**6+1)<p and 21-1>18
assert 200<p and 4 < 30000//2
assert 40**2*Q(1,2**54)<Q(1,100)
assert 10**15+2**300<p and 10000//2 > 101
print('PASS fixed seed Cauchy split, generator at exit and vertical comparisons')

# x >= S^8. 100 pi(H+100)+100 log M + 20 log(1+x) < 2^18 sqrt(x).
assert 400*101+100000+40 < 2**18 and 2**118<s**4
assert Q(1,2**56)-Q(1,2**100) > nu
assert Q(1,2**73)-Q(1,2**100)>Q(1,2**78)
assert Q(1,2**78)-Q(1,2**100)>Q(1,2**82)
assert c/4-Q(a,2**24)>c/8 and Q(18,2**25)>Q(1,2**22)
assert 10*2**300 < p and 30000>300
# 1+exp(30 pi)<exp(96), exp(60+96)(exp(32)+4exp(96))/2<exp(260).
assert 30*Q(22,7)+1<96 and 60+96+96+2<260
assert 2*delta*Jrate<nu/2 and Jrate*s**9*delta>1
assert Q(4,nu)<2**260 and 10*2<2**(350-260-70)
assert 6*2*a*d < nu*r and 2*a*d < min(nu/2,c/2-Q(a,2**24))
print('PASS absorption margins, analytic amplitudes and all-order log envelope')

# J=S^4, m*=S^10, N=m+S^3. At |h|<=7/N use direct Cauchy at J.
assert 7*8*2 < s**6
assert 8*56*2 < p and 30000>2 and 4-10+5==-1
assert 2**1024 > 32*1024**5 and Q(1025,1024)**5<2
assert 4*E0**2+4*E0<s and 64*3**70<s and 10*s**10<s**11
assert 202 < 2**245*delta/4 == 256
assert (2**245-1)*delta/4 > 255
assert 16*4/delta<s**6
assert 32*3**351*Jrate+64/delta**2 < s**3
assert 4*Jrate < s**3
print('PASS new angular arc, physical threshold, outer coefficient and derivative costs')

assert 500*1024**15<2**1024 and Q(1025,1024)**15<2
assert 30*200*3**15*3**351*Jrate**15 < s
for j in (13,15):
    assert 2+2*3**351*Jrate**j*factorial(j)*4**(j+1)<s
assert 2*3**351*Jrate**12*factorial(12)<s
assert 13<s**(120-118) and 17<s**(144-136-1)
print('PASS remote Taylor charges through degree 14, S^60 difference bound and S^72 error')
