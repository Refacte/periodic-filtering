"""Exact independent-interval windows. The full initialized prefix starts at deficit zero."""
from fractions import Fraction as F
from boxes133 import debit,loss
from random import Random
from math import prod
assert __debug__
def combine(a,b):
    if a is None:return b
    if b is None:return a
    return tuple(tuple(max(a[i][k]+b[k][j] for k in (0,1)) for j in (0,1)) for i in (0,1))

def windows(head,steps,rho=F(1,4096)):
    """Yield first step (1-based), last step, sharp worst cost. No materialized prefix."""
    assert head==(0,0) and type(rho)==F and 0<rho<1
    l=1
    p=F(1)
    left,right=[],[]
    def top(stack):
        return stack[-1][-1] if stack else None
    for n,(r,x) in enumerate(steps,1):
        assert type(r)==F and 0<r<1 and len(x)==2 and 0<=x[0]<=x[1]
        A=tuple(tuple(loss(a,b,r) for b in x) for a in head)
        head=x
        right.append((r,A,combine(top(right),A)))
        p*=r
        while True:
            if not left:
                while right:
                    q,B,_=right.pop()
                    left.append((q,B,combine(B,top(left))))
            q=left[-1][0]
            if p>rho*q:break
            p/=q
            l+=1
            left.pop()
        assert l==1 or p<=rho
        yield l,n,max(map(max,combine(top(left),top(right))))
def exercise(n,rho,rng,caps):
    boxes=[(0,0)]+[tuple(sorted(F(rng.randint(0,7),8) for _ in range(2))) for _ in caps]
    answer=list(windows(boxes[0],zip(caps,boxes[1:],strict=True),rho))
    assert len(answer)==n
    for i,(l,m,c) in enumerate(answer,1):
        assert m==i and 1<=l<=m and prod(caps[l:m])>rho
        assert l==1 or prod(caps[l-1:m])<=rho
        assert debit(boxes[l-1:m+1],caps[l-1:m])==c
    return len(answer)
if __name__=='__main__':
    rng=Random(590360)
    count=0
    for i in range(60):
        n=rng.randint(1,35)
        rho=F(rng.randint(1,30),32)
        count+=exercise(n,rho,rng,[F(rng.randint(1,19),20) for _ in range(n)])
    for a in (0,1):
        ratios=[F(k-21,k+3) for k in range(272+a,624,2)]
        count+=exercise(len(ratios),F(1,4096),rng,ratios)
    print("PASS sliding vs fresh interval programs",count)
    assert not list(windows((0,0),[]))
    assert [j[0] for j in windows((0,0),[(F(1,2),(0,1))]*7,F(1,4))]==[1,1,2,3,4,5,6]
    for head,r,x in [((0,1),F(1,2),(0,1)),((0,0),F(0),(1,1)),((0,0),F(1),(0,1)),((0,0),F(1,2),(2,1))]:
        try:list(windows(head,[(r,x)]))
        except AssertionError:continue
        raise ValueError
    assert F(4095,4097)>F(1999,1000)*F(4095,8192)
    assert F(4095,4097)<2*F(4095,8192)
    print("PASS exact product ties, four exclusions and two budget comparisons")
