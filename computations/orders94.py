'''Arbitrary monic recurrence lower bounds and exact algebraic upper designs.
Run python -B -S orders94.py. See the proof alongside the result in the paper.'''
from modes94 import series
from finite93 import *
from fractions import Fraction as F
from amplitude93 import proof as orbit

def invnorm(Y,B,d):
    # Midpoints give exact rational matrix. Use the squared Frobenius norm.
    n=d+1
    mat=[[F(Y[B+i+j].mid(),S)*F(563,1000)**(i+j) for i in range(n)]
         +[int(j==i) for i in range(n)] for j in range(n)]
    for k in range(n):
        p=mat[k][k]
        need(p!=0)
        mat[k]=[t/p for t in mat[k]]
        for j in range(n):
            if j!=k:mat[j]=[t-mat[j][k]*b for t,b in zip(mat[j],mat[k])]
    need(all(mat[i][j]==int(i==j) for i in range(n) for j in range(n)))
    return sum(x*x for row in mat for x in row[n:])

def integer_bounds(m,X):
    # Cell boxes from each true pair out to 2e-5, with fixed origin.
    for j in range(1,32):
        _,_,_,u,v=m.cell(X[j],X[j+1])
        m.curvature(X[j],X[j+1],u,v)
    # Upper Hessian on smaller boxes about the same true solution.
    prev=R(0)
    for j in range(184):
        _,_,_,u,v=m.cell(X[j].pad(S//10**12) if j else R(0),X[j+1].pad(S//10**12))
        left=right=R(0)
        for t,sign in ((u,-1),(v,1)):
            w=2*sign/m.slope(t);pos(w)
            left+=w*(1-t)*(1-t+m.r*t)
            right+=w*t*(1-t+m.r*t)
        if j:lt((prev+left)/2,12)
        prev=right
    lt(prev/2,12)

def trial(m,X,Y,q,z,N,d):
    B=N-d
    poles=[z**j for j in range(d)]
    p=[R(1)]
    for t in poles:
        p=[a-t*b for a,b in zip([R(0)]+p,p+[R(0)])]
    # Use rational proposed heights until N-1. Since one pole is 1,
    # X and X-c have the same annihilator.
    H=Y[:N]
    for i in range(N,185):
        H.append(-sum(p[j]*H[i-d+j] for j in range(d)))
    cost=R(0)
    for i in range(1,185):
        err=mag(H[i]-X[i]);lt(err,R(1,10**12))
        within(H[i],R(5,100),R(13,100))
        cost+=m.p[i]*err**2
    # Beyond site 160, isolate each mode of H-q by a Lagrange polynomial.
    amp=R(0)
    for t in poles:
        a=[h-q for h in H[160:160+d]]
        for v in poles:
            if t is not v:
                need((t-v).l>0 or (t-v).h<0)
                a=[(u-v*w)/(t-v) for w,u in zip(a,a[1:])]
        need(len(a)==1)
        amp+=mag(a[0])
    lt(amp,R(1,1000))
    return m.L*(12*cost+4*m.p[184]/(1-m.r))

def main():
    orbit()
    row=json.loads(Path(__file__).with_name('proposals93.json').read_text())[0]
    L=read(row['lambda']).pad(S//10**85)
    m=Model(L)
    _,A,z,s,_=series(L,2)
    q=m.c-A
    within(q,R(86,1000),R(87,1000));within(z,-R(55,100),-R(54,100))
    lt(R(563,1000)**2,m.r)
    Y=[R(0)]+[read(v) for v in row['ref'][:183]]+[q]
    X=[R(0)]+[y.pad(S//10**48) for y in Y[1:]]
    for u in X:lt(mag(u-m.c),R(9,10))
    integer_bounds(m,X)
    Z=[m.c-x for x in X]
    for v in Z:need(v.h-v.l<=3*S//10**48)
    for N in (24,25):
        p=[L*t for t in m.p]
        # Full-price excess for scalar delayed feedback, every stride
        radius=R(9,10**9)
        for B in range(N):
            det=Z[N]*Z[B+1]-Z[N+1]*Z[B]
            lt((4*radius)**2,det**2)
        single=R(6,5)*p[N+1]*radius**2
        lt(R(1,10**29),single)
        print(N,'scalar lower > 1e-29')
        last=single
        for d in range(2,7):
            B=N-d;n=d+1
            ht=trial(m,X,Y,q,z,N,d)
            H=invnorm(Z,B,d)
            # lower candidate from 90 percent inverse-squared norm.
            low=F(9,10)*F(6,5)*F(p[B].l,S)/(H*n)
            need(low<F(p[N+d].l,S)*F(1,100*50000**2))
            need(H*(F(11,10)*n*low*F(5,6)/F(p[B].l,S)+11*n*n*F(2,10**48)**2)<1)
            k=0
            while low<=F(1,10**k):k+=1
            t=0
            while ht.h*10**(t+1)<S:t+=1
            bound={2:F(2,10**10),3:F(12,10**9),4:F(3,10**7),5:F(8,10**4),6:F(52,100)}[d]
            need(F(ht.h,last.l)<bound)
            print('d',d,'lower > 10^-'+str(k),'upper < 10^-'+str(t),'ratio <',str(bound))
            if d==2: lt(ht,R(71,10**40))
            if d==6: lt(ht,R(26,10**82))
            lt(ht,last)
            last=R(low.numerator,low.denominator)
if __name__=='__main__':main()
