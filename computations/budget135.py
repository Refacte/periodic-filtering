"""Exact error budgets and comparison extremizers. All inputs here are synthetic."""
from fractions import Fraction as F
from random import Random
from signedhull135 import solve
from math import prod
assert __debug__
# Theorems 374 and 376, extending the uniform135 bounds.
assert 57700*F('.585')**24<F('.15')
assert 57700*F('.33')**12<F('.10') and F('.33')**(12*270)<F(1,2)
assert 57700*F(1,10**6)<F('.10')
assert F('.30')**270+3*271*F('.1')**270< F(1,3)**270
assert F(272,271)*F('.1')<F(1,3)
a=F(370,359)**12*F(370**2,738)
assert a<F('266.462') and a*F('1e-7')<F('.0000267')<F('.00002765')
assert a*F('.00030')<F('.08092765')
assert 2*F(1,3)**370<F('1e-7') and F(371,370)**14<3
print("PASS linear sample and first-reserve margins", (10**6*a).__ceil__())
for h in [370,371]:
    p=F(1);v=F(0)
    for k in range(h,2001,2):
        p*=F(k-21,k+3)
        t=prod(F(h-21+2*j,k-19+2*j) for j in range(12))
        assert p==t and p>F(359,k)**12
        v+=F(1,10**7)*F(370,k)**14/p
        assert v<F('.0000267')
print('PASS product, cancellation and worst adverse fees for both starts through 2000')
# Test the all-interval assertion for nonincreasing transformed slopes.
rng=Random(375);total=0;intervals=0
for rep in range(45):
    n=rng.randrange(2,18)
    b=F(0) if rep%4==0 else F(rng.randrange(1,20),17)
    r=[F(rng.randrange(1,12),12) for i in range(n)]
    H=sorted((F(rng.randrange(9),7) for i in range(n)),reverse=True)
    T=[F(1)];S=[F(0)]
    for x,h in zip(r,H):
        T.append(T[-1]/x**2)
        S.append(S[-1]+h*(T[-1]-T[-2]))
    j=0
    for m in range(1,n+1):
        def g(i):return (b+S[m]-S[i])/(T[m]-T[i])
        while j+1<m and g(j+1)<=g(j):j+=1
        assert j==min(range(m),key=lambda i:(g(i),-i))
        q,v=solve(r[:m],[b+S[m]-S[i] for i in range(m)])
        e=[x*y for x,y in zip(q,v)]
        assert e==[(T[i+1]-T[i])*(H[i] if i<j else g(j)) for i in range(m)]
        assert all(e[i]>=S[i+1]-S[i] for i in range(m))
        assert sum(e)==b+S[m]
        e.extend([F(0)]*(n-m))
        for l in range(n):
            for u in range(l+1,n+1):
                assert sum(e[l:u])<=b+S[u]-S[l]
                intervals+=1
        total+=1
print('PASS all-end optimal cost vectors and subintervals including future ends',total,intervals)
