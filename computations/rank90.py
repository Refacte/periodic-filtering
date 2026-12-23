'''Exact comparison of the two quadratic formulas on synthetic cell pairs.
No floating point. The first evaluation uses the original cell variables
and a Gram recurrence. The second uses the innovation projection.
Run python -B -S rank90.py. Does not check analytic orbit estimates.
'''
from fractions import Fraction as F

def check(p):
    if not p: raise ArithmeticError("identity failed")

def gram(t,y):
    # Sum t^j x_j x_j' with x_j=(1,S_j,j), via the triangular recursion.
    L=((1,0,0),(1,y,0),(1,0,1))
    G=[[F(0)]*3 for i in range(3)]
    for i in range(3):
        for j in range(3):
            v=F(int(i==j==0))+t*sum(L[i][p]*G[p][q]*L[j][q]
                    for p in range(i+1) for q in range(j+1))
            G[i][j]=v/(1-t*L[i][i]*L[j][j])
    return G

def test(r,g,V,M,a,h,theta,K,free):
    def gh(i):return g[i%2]
    def H(i):return h[i%2]*theta**(i//2)
    def A(i):return a[i%2]
    t=r**K
    y=H(K)
    check(all(H(i+K)==y*H(i) and A(i+K)==A(i) and
              gh(i+K)==gh(i) for i in range(4)))
    G=gram(t,y)
    # One variable per seed and optionally one for b. The last slot is 1.
    size=K+int(free)+1
    U=[[F(0)]*size for i in range(size)]
    U[0][0]=M[0]/t
    def coord(i):
        j=i%K
        shift=int(i==K)
        v={j:(1,0,0),size-1:(shift*H(j),(y if shift else 1)*H(j),0)}
        if free:v[K]=(-shift*A(j),0,-A(j))
        return v
    def add(x,z,c):
        for i,u in x.items():
            for j,v in z.items():
                U[i][j]+=c*sum(u[p]*v[q]*G[p][q] for p in range(3) for q in range(3))
    for i in range(K):
        l=i%2
        p=V[l]-M[l]
        cross=V[l]*g[l]
        q=V[l]*g[l]**2+r*M[1-l]
        check(p>0 and p*q>cross**2)
        w=r**i/t
        u,v=coord(i),coord(i+1)
        add(u,u,w*p)
        add(u,v,w*cross)
        add(v,u,w*cross)
        add(v,v,w*q)
    for i in range(size-1):
        check(U[i][i]>0)
        for j in range(i+1,size):
            for k in range(i+1,size):
                U[j][k]-=U[j][i]*U[i][k]/U[i][i]
    direct=U[-1][-1]
    X=[H(i)+g[i]*H(i+1) for i in range(2)]
    Y=[A(i)+g[i]*A(i+1) for i in range(2)]
    def inner(u,v,z):
        return (V[0]*u[0]*v[0]+r*V[1]*u[1]*v[1])/(1-r*r*z)
    pred=inner(X,X,theta**2)
    if free:pred-=inner(X,Y,theta)**2/inner(Y,Y,1)
    check(direct>0 and direct==pred/(1-t*y)**2)
    return 1

n=0
for r in [F(1,20),F(2,3)]:
    for free in (False,True):
        for K in range(1,11):
            n+=test(r,[r]*2,[F(1)]*2,[(1-r)/2]*2,[F(1)]*2,[1,-1],1,K,free)
            if K%2==0:
                for theta in (F(1,5),F(29,30),F(1)):
                    n+=test(r,[F(1,8),F(1,10)],[F(1),F(11,10)],[F(1,2)]*2,
                            [F(3),F(2)],[1,F(-2,3)],theta,K,free)
print('PASS',n,'exact full-cell and projected minima, including odd critical strides and theta=1')
