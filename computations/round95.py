'''Grid filter and interval design test. Python -B -S round95.py.
Input premise is the enclosure in orders94.py (first row of proposals93).
Run amplitude93.py, orders94.py and replay94.py too. The stream only tests
the realization. The risk and long time estimates are in Sections 269-272.'''
from finite93 import I,S,R,expneg,read,need,mag,lt,threshold,pos
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import json

def roundq(x,m):
    return (2*x+m)//(2*m)

def coefficients(Y,N):
    # Rational elimination of midpoint moments, simultaneous inverse.
    a=[F(v.mid(),S) for v in Y]
    mat=[a[i:i+N]+[F(int(i==j)) for j in range(N)]+[-a[i+N]] for i in range(N)]
    for j in range(N):
        t=mat[j][j]
        need(t>0)
        mat[j]=[w/t for w in mat[j]]
        for i in range(N):
            if i!=j:
                t=mat[i][j]
                mat[i]=[u-t*v for u,v in zip(mat[i],mat[j])]
    v=[row[-1] for row in mat]
    L=max(sum(map(abs,row[N:2*N])) for row in mat)
    err=F(max(max(t.h-t.mid(),t.mid()-t.l) for t in Y),S)
    need(2*L*N*err<1)
    rad=2*L*err*(1+sum(map(abs,v)))
    def interval(a):
        x,y=a-rad,a+rad
        return I(x*S//1,-(-y*S//1))
    return [R(1)]+list(map(interval,reversed(v)))

def design(N,free,p):
    row=json.loads(Path('proposals93.json').read_text())[0]
    L=read(row['lambda']).pad(S//10**85)
    pos(threshold(I(L.l)));pos(-threshold(I(L.h)))
    m=1/L
    r=expneg(L)
    sy=1-r
    z=-1/(1+I(isqrt(sy.l*S),isqrt(sy.h*S)+1))
    Y=[m*m]+[m*m-read(a).pad(S//10**48) for a in row['ref'][:2*N-1]]
    if free:
        D=[a*r**i for i,a in enumerate(coefficients(Y,N))]
    else:
        D=[R(1)]
        for j in range(N):
            D=[x-r*z**j*y for x,y in zip(D+[R(0)],[R(0)]+D)]
    P=[L*r**i*Y[i] for i in range(N)]
    U=[sum(D[i]*P[k-i] for i in range(k) if k-i<N) for k in range(1,N+1)]
    B=2**(p+(2*N-1).bit_length())
    def quant(A):
        q=[roundq(v.mid()*B,S) for v in A]
        e=sum(mag(v-R(a,B)) for v,a in zip(A,q))
        lt(e,R(1,2**p))
        return q
    u,d=quant(U),quant(D)
    need(d[0]==B)
    # Verify the rounded inverse by a simple geometric bound in this example.
    need(sum(map(abs,d[1:]))*4 < 3*B and sum(map(abs,u))<3*B)
    return B,u,d,m

def stream(N,free,p):
    B,u,d,m=design(N,free,p)
    H=2**p
    # Tests input difference processing with unbounded affine background.
    # Sawtooth bounded errors of size <=1/2, curvature exactly 1/2.
    data=[H*(2**136+t*2**102)+H*t*t//4 + ((H*(137*t%263))//262-H//2)
          for t in range(4098)]
    g=[c-2*b+a for a,b,c in zip(data,data[1:],data[2:])]
    need(max(map(abs,g))<=3*H)
    y=[]; worst=0
    for t in range(len(g)):
        acc=sum(u[i]*g[t-i] for i in range(min(N,t+1)))
        acc-=sum(d[i]*y[t-i] for i in range(1,min(t,N)+1))
        need(abs(acc)<9*(1+4*8**2)*5*H*B)
        y.append(roundq(acc,B))
        need(abs(y[t])<=12*H+2)
    # Exact rounded-coefficient impulse response, no rounding in convolution.
    # a[k] / B^(k+1) is coefficient k. Compare selected outputs in grid units.
    a=[];K=200
    for k in range(K):
        h=(u[k] if k<N else 0)*B**k
        a.append(h-sum(d[i]*a[k-i]*B**(i-1) for i in range(1,min(k,N)+1)))
    W=[v*B**(K-i-1) for i,v in enumerate(a)];scale=B**K
    # Use weighted norm at 6/5 for discarding all lags >=200.
    rho=F(6,5)
    den=1-sum(abs(v)*rho**i for i,v in enumerate(d[1:],1))/B
    need(den>0)
    tail=3*H*rho**(-K)*sum(abs(v)*rho**i for i,v in enumerate(u))/(B*den)
    # For larger p, tail bound via direct rational inverse residual instead.
    residual=sum(abs(sum(d[i]*W[k-i] for i in range(1,N+1) if k-i<K))
                 for k in range(K,K+N))
    tail=min(tail,F(3*H*residual,scale*(B-sum(map(abs,d[1:])))))
    need(tail<F(1,100))
    for t in [0,1,5,16,100,255,511,1023,2047,4095]:
        val=sum(W[i]*g[t-i] for i in range(min(K,t+1)))
        worst=max(worst,abs(val-y[t]*scale))
        delta=data[t+1]-data[t+2]
        C=1<<max(p,abs(delta).bit_length()+2)
        mq=roundq(m.mid()*C,S)
        lt(mag(m-R(mq,C))*abs(delta),R(1,2))
        out=data[t+2]+roundq(mq*delta,C)+y[t]
        need(abs((out-data[t+2]-y[t])*C-mq*delta)*2<=C)
    need(F(worst,scale)+tail<=2)
    print('PASS',('free' if free else 'prescribed'),N,p,'fractional bits, 4096 steps, 10 direct checks < 2 grid units')
if __name__=='__main__':
    for n,p in [(3,40),(5,80),(7,104),(9,72)]:
        for free in [False,True]:
            stream(n,free,p)
