"""Exact independent observer of the implementation. Run from the article Notes."""
from fractions import Fraction as F
import sys
from cuts import minimize

def posdet(matrix):
    A=[r[:] for r in matrix]
    P=F(1)
    for j in range(len(A)):
        pivot=A[j][j]
        assert pivot>0
        P*=pivot
        for k in range(j+1,len(A)):
            ratio=A[k][j]/pivot
            A[k]=[a-ratio*b for a,b in zip(A[k],A[j])]
    return P

def dot(v,w):return sum(x*y for x,y in zip(v,w))

def observe(d):
    target=[F(1,k+7)*(-1)**k for k in range(d)]
    weights=[F(2*k+1,2*k+3) for k in range(d)]
    previous=None
    updates=negative=0
    def oracle(c):
        nonlocal updates,negative,previous
        frame=sys._getframe(1).f_locals
        t=frame['t']
        H=[[F(int(a),frame['D']) for a in r] for r in frame['H']]
        assert all(H[i][j]==H[j][i] for i in range(d) for j in range(i))
        determinant=posdet(H)
        if previous and previous[0]+1==t:
            j0,H0,c0,g,old=previous
            v=[dot(row,g) for row in H0]
            q=dot(g,v)
            assert q>0
            fac=(1+F(1,8*d*d))**2 * F(d*d,d*d-1)
            h=F(1,16*d**3 * 4**((2*t+d-1)//d))
            assert determinant*(1+F(1,4*d))**2<old
            for i in range(d):
                for j in range(d):
                    a=fac*(H0[i][j]-2*v[i]*v[j]/((d+1)*q))
                    raw=H[i][j] - (d*h if i==j else 0)
                    assert raw<=a<raw+h
                    if a<0:negative+=1
            offset=[(a-b)*(d+1) for a,b in zip(c0,c)]
            r=dot(g,offset)/q
            assert offset==[r*x for x in v] and r>0
            assert (1-F(1,8*d))**2<=r*r*q<=1
            updates+=1
        g=[z*((x>y)-(x<y)) for x,y,z in zip(c,target,weights)]
        previous=t,H,c[:],g,determinant
        return sum(z*abs(x-y) for x,y,z in zip(c,target,weights)),g
    result=minimize(d,F(7,5),d,F(1,32),oracle)
    assert result['upper']<F(1,32) and negative>0
    return updates,negative
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    tests=[observe(d) for d in range(2,6)]
    assert sum(a for a,b in tests)==2356 and sum(b for a,b in tests)==16310
    print('PASS exact matrix steps',tests)
