"""Formal inverse coefficients, Theorem 56. No numerical phase samples needed.
Monomial keys list indices with repetition. Index 2j denotes a_j, 2j+1 denotes b_j.
lambda = H + sum(inv[r] H^(-r)); v/(4*pi^2) = sum(param[r] H^(-r)).
"""
from fractions import Fraction as Q

def times(a,b):
    d={}
    for i,x in a.items():
        for j,y in b.items():
            key=tuple(sorted(i+j))
            d[key]=d.get(key,0)+x*y
    return {k:x for k,x in d.items() if x}

def add(a,b,s=1):
    d=a.copy()
    for i,x in b.items():
        d[i]=d.get(i,0)+s*x
        if not d[i]:del d[i]
    return d

def product(a,b,n):
    d=[{} for _ in range(n+1)]
    for i,x in enumerate(a[:n+1]):
        if x:
            for j,y in enumerate(b[:n+1-i]):
                if y:d[i+j]=add(d[i+j],times(x,y))
    return d

def profile(n):
    return [{():1},{}]+[{(j,):(-1)**j} for j in range(2,n+1)]

def coefficients(n):
    if not isinstance(n,int) or n<1:raise ValueError('positive order required')
    A=profile(n+1)
    inv=[{}]
    param=[{}]
    power=[{():1}]
    for r in range(1,n+1):
        power=product(power,A,n+1)
        inv.append(add({},power[r+1],-Q(1,r)))
        param.append(add({},power[r-2],Q(2,r)) if r>=2 else {})
    return inv,param

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    n=18
    inv,param=coefficients(n+3)
    assert inv[1:7]==[{(2,):-1},{(3,):1},{(2,2):-1,(4,):-1},
                     {(2,3):3,(5,):1},{(2,2,2):-2,(2,4):-4,(3,3):-2,(6,):-1},
                     {(2,2,3):10,(3,4):5,(2,5):5,(7,):1}]
    # Independently solve z=x A(z) by comparing degrees.
    A=profile(n+1)
    z=[{}, {():1}]
    for i in range(2,n+3):
        v=A[i-1]
        for a in reversed(A[:i-1]):
            v=product(z,v if isinstance(v,list) else [v],i-1)
            v[0]=add(v[0],a)
        z.append(v[i-1])
    assert product(z,z,n+3)==param
    assert product(z[1:],[{():1}]+inv[:n+1],n+1)==[{():1}]+[{}]*(n+1)
    assert all(inv[r][(r+1,)]==(-1)**r for r in range(1,n+1))
    print('PASS exact formal lambda through 18, parameter through 21, all symbols free')

