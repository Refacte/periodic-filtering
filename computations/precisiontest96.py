"""Independent arithmetic checks for Gauss-review96.md. Standard Python 3.
Reorders streaming/impulse calculations, checks every step with a posteriori
inverse defect, and checks signed determinant identities by exact rationals.
The input enclosures for coefficient design are those of edition 95."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import prod
from itertools import combinations
from round95 import design, roundq, need

def det(a):
    a = [list(map(F, row)) for row in a]
    z = F(1)
    for i in range(len(a)):
        if not a[i][i]:
            k = next((j for j in range(i+1, len(a)) if a[j][i]), None)
            if k is None:
                return F(0)
            z = -z
            a[i], a[k] = a[k], a[i]
        z *= a[i][i]
        for j in range(i+1,len(a)):
            m = a[j][i]/a[i][i]
            for k in range(i,len(a)):
                a[j][k] -= m*a[i][k]
    return z

def determinant_tests():
    count = 0
    for z in (-F(3,5),-F(7,8),-F(11,13)):
        for q in (F(2,3),-F(5,7),-F(13,14)):
            for n in range(1,9):
                D = det([[1/(1-q*z**(i+j)) for j in range(n)] for i in range(n)])
                W = q**(n*(n-1)//2)*prod((z**j-z**i)**2 for i,j in combinations(range(n),2))
                need(D*prod(1-q*z**(i+j) for i in range(n) for j in range(n))==W)
                count += 1
    print('PASS',count,'signed and positive Cauchy determinants')
    count = 0
    for z in (-F(3,5),-F(7,8)):
        for q in (F(2,3),-F(5,7)):
            nodes = [z**j for j in (0,1,2,4,5,7,8,9)]
            masses = [(1 if j!=2 else -1)*q**j/(j+1) for j in range(len(nodes))]
            def L(f):
                return sum(b*f(t) for b,t in zip(masses,nodes))
            for n in range(1,7):
                H = [[L(lambda t:t**(i+j)) for j in range(n)] for i in range(n)]
                D = det(H)
                need(D!=0)
                def Q(t):
                    P = [H[i]+[L(lambda x:x**(i+n))] for i in range(n)]
                    return det(P+[[t**j for j in range(n+1)]])/D
                Qvals = list(map(Q,nodes))
                need(all(sum(c*u*t**i for c,u,t in zip(masses,Qvals,nodes))==0 for i in range(n)))
                for x in (-F(4,5),F(3,4)):
                    J = [[L(lambda t:t**(i+j)/(1-x*t)) for j in range(n+1)] for i in range(n+1)]
                    R = lambda t:t**n+2*t**(n-1)-3
                    lhs = sum(c*u*R(t)/(1-x*t) for c,u,t in zip(masses,Qvals,nodes))
                    need(lhs==x**n*R(1/x)*det(J)/D)
                    count += 1
    print('PASS',count,'modified determinant identities, signed measures with missing powers')

def direct(n,free,p):
    B,u,d,m = design(n,free,p)
    H = 2**p
    samples = [H*(2**136+t*2**102)+H*t*t//4+(H*(137*t%263))//262-H//2 for t in range(4098)]
    g = [samples[i+2]-2*samples[i+1]+samples[i] for i in range(4096)]
    def delta(i):
        return samples[i+1]-samples[i+2]
    # Two extra tests. Reverse the signal by sign and stress the state with
    # full-scale alternating noise and discontinuous bounded curvature.
    tests = [g,[-x for x in g],[H*((-2 if i%2 else 2)+(1 if i%5<2 else -1)) for i in range(4096)]]
    need(max(abs(x) for row in tests for x in row)<=3*H)
    # Compute a dyadic FIR approximation to the rounded linear transfer.
    # Its coefficients need not be correct individually. Instead certify the
    # total l1 residual including every omitted high coefficient.
    scale = 1<<(p+40)
    K = 256
    w = []
    for j in range(K):
        curr = (scale*u[j] if j<n else 0)-sum(d[i]*w[j-i] for i in range(1,min(j,n)+1))
        w.append(curr//B)
    residual = sum(abs((scale*u[j] if j<n else 0) -
                      sum(d[i]*w[j-i] for i in range(n+1) if 0<=j-i<K))
                   for j in range(K+n))
    margin = B-sum(map(abs,d[1:]))
    need(margin>0)
    err = F(3*H*residual,scale*margin)
    need(err<F(1,10000))
    peak = 0
    for row in tests:
        state = [0]*n
        buf = [0]*n
        for j,x in enumerate(row):
            buf = [x]+buf[:-1]
            raw = sum(a*b for a,b in zip(u,buf))-sum(a*b for a,b in zip(d[1:],state))
            y = roundq(raw,B)
            need(2*abs(y*B-raw)<=B)
            state = [y]+state[:-1]
            ref = sum(a*b for a,b in zip(w,row[max(0,j-K+1):j+1][::-1]))
            peak = max(peak,abs(ref-y*scale))
            if row is g:
                # Negative ramp and half-grid ties at the affine interface.
                for diff in (delta(j), -delta(j),0,1,-1):
                    C = 1<<max(p,abs(diff).bit_length()+2)
                    M = roundq(m.mid()*C,10**108)
                    need(2*max(H,abs(diff))*max(abs(v*C-M*10**108) for v in (m.l,m.h))<=C*10**108)
    need(F(peak,scale)+err<2)
    return sum(map(len,tests))

if __name__=='__main__':
    need(sha256(Path('proposals93.json').read_bytes()).hexdigest() ==
         'a0e7b47e57b66ed5e85806e434c808bd769ecaf6ddafe019da34a9122f255401')
    determinant_tests()
    for m in range(1,35):
        for x in range(-200,201):
            need(2*abs(x-m*roundq(x,m))<=m)
    print('PASS 13634 nearest-integer rounding checks')
    count = sum(direct(n,free,p) for n,p in [(3,40),(5,80),(7,104),(9,72)] for free in (False,True))
    print('PASS',count,'stream updates against certified FIR reference, each within two grid steps')
