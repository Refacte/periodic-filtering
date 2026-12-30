"""Prescribe any finite even support. No grid or literal bank weights are expanded.
Each pair (L,A) specifies 2^(A-L*t) divided by the first moment of 2^(-L*v).
"""
from fractions import Fraction as Q
import json

def groups(s):
    s=list(s)
    if not all(type(i) is int and i>=2 and i%2==0 for i in s):
        raise ValueError('Positive even lags only')
    out=[]
    for i in sorted(set(s)):
        if out and out[-1]==[i-2]:out[-1].append(i)
        else:out.append([i])
    return out

def construct(s):
    blocks=groups(s)
    poles=[(8,0)]
    for G in reversed(blocks):
        b=G[-1]-1
        v,c=poles[-1]
        E=4*v+17
        L=4*E+17 if len(G)==2 else E+1
        poles.append((L,c-v*b+E+L*(b-1)))
    return list(reversed(poles))

def check(s):
    s=list(s)
    G=groups(s)
    f=construct(s)
    k=len(set(s))
    assert f[0][0]+6<=14*4**k
    assert len(f)==len(G)+1 and f[-1]==(8,0)
    def value(j,t):return f[j][1]-f[j][0]*t
    def top(t):return max(value(j,t) for j in range(len(f)))
    for j,g in enumerate(G):
        L=f[j][0];K=f[j+1][0]
        E=4*K+17
        b=g[-1]-1
        r=b-1
        assert L>K and value(j,r)-value(j+1,b)==E
        assert value(j,r)-value(j+1,r)>=41 and value(j,b)-value(j+1,b)<=-1
        for a in (r,b,b+1,b+2):
            ex=[value(i,a) for i in range(len(f))]
            u=ex.index(max(ex))
            assert all(abs(d-e)>=1 for d,e in zip(ex,ex[1:]))
            assert all(d<e for d,e in zip(ex[:u],ex[1:u+1]))
            assert all(d>e for d,e in zip(ex[u:],ex[u+1:]))
        for i in g:
            d,H=(E,L) if i==r else (K,K)
            assert top(i-2)-top(i-1)>=4*d+17
            assert top(i)-top(i+1)<=d and top(i-1)-top(i)<=H
            assert 8<=H<=5*d and 4*d+13<=L
        if r and r not in s:
            assert len(g)==1
            t=max(1,r-2)
            assert top(t-1)-top(t)<=L and top(r)-top(r+1)>=E
    return len(f)

def run():
    assert __debug__
    b=Q('0.0221')
    assert b*b>Q(1,2048)
    assert 2*b+2*Q(1,2048*256**2)<Q('.211')**2
    assert Q('.422')/256+Q(1,2048*256**4)<Q('.0021')
    assert 32*25*Q(8,256)**2*b<Q('.018')
    assert Q('.211')*Q('1.018')/(1-Q('.211')/256)<Q('.216')<Q('.227')<Q('.827')**2/3
    assert Q(1,2048)-Q(48,2**17)==Q(1,2**13)
    assert Q(3,2**49)<Q(1,2400)
    assert Q(15**4*6,2**147)<Q('1.75')
    assert groups(iter([2,4]))==[[2,4]]
    assert construct(iter([2,4]))==construct([2,4])
    print('PASS improved schedule arithmetic')
    # DP for maximum number of selected positions spaced at least four.
    for mask in range(4096):
        s={2*(j+1) for j in range(12) if mask>>j&1}
        a,b=0,0
        for i in range(2,25,2):
            a,b=b,max(b,a+(i in s))
        assert check(s)==b+1
    print('PASS all 4096 patterns through lag 24, independent spacing DP')
    for x in [10**9,10**30,10**100]:
        for gaps in ([],[2],[4],[2,4],[4,6],[2,4,6,8],[2,4,8,10,12]):
            assert check([2,6,8]+[x+i for i in gaps]+[2*x+2,2*x+4])>=4
    assert check(list(range(2,258,2)))==65
    print('PASS 21 remote patterns to 101 digits and a 128-site run')
    for bad in [[0],[-2],[3],[False],[2.0]]:
        try:construct(bad)
        except ValueError:continue
        raise AssertionError('invalid index accepted')
    print('PASS five invalid supports rejected')

if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError('Enable assertions')
    if len(sys.argv)==1:run()
    else:
        S=sorted(set(map(int,sys.argv[1:])))
        print(json.dumps(dict(support=S,coefficients=construct(S),
            width_power_of_two=-14*4**len(S)),indent=2))
