'''Demonstration of Section 300 on interval-designed rounded filters.
Uses mpmath for the offline realization. Streaming comparisons use integers.
Run python -B rotations96.py. This is a diagnostic, not a verified factorizer.'''
from mpmath import mp
from round95 import design,roundq,need
mp.dps=120
def factors(n,B,u,d):
    # State coordinates are the next n impulse values. The shift has
    # observability Gramian G in the weighted norm with rho=5/4.
    rho=mp.mpf(5)/4
    C=mp.zeros(n);b=mp.zeros(n,1)
    for i in range(n-1):C[i,i+1]=1
    for j in range(n):
        C[n-1,j]=-mp.mpf(d[n-j])/B
        b[j]=(mp.mpf(u[j])-sum(d[i]*b[j-i] for i in range(1,j+1)))/B
    need(b[0]*B==u[0])
    G=mp.zeros(n);G[0,0]=1;V=rho*C
    for j in range(11):
        G+=V.T*G*V;V=V*V
    need(mp.norm(V)<mp.mpf('1e-65'))
    R=mp.cholesky(G).T
    A=rho*R*C*R**(-1);b=R*b
    c=(R**(-1))[0,:]
    def rotation(H,i,j):
        a=H[i-1,j];b=H[i,j]
        if b==0:return mp.eye(H.rows),mp.mpf(1),mp.mpf(0)
        t=mp.sqrt(a*a+b*b)
        U=mp.eye(H.rows);U[i-1,i-1]=U[i,i]=a/t
        U[i-1,i]=b/t;U[i,i-1]=-b/t
        return U,a/t,b/t
    for j in range(n-2):
        for i in range(n-1,j+1,-1):
            U,_,_=rotation(A,i,j)
            A=U*A*U.T;c=c*U.T;b=U*b
    T=mp.zeros(n+1,n)
    T[0,:]=c;T[1:,:]=A
    need(mp.norm(T.T*T-mp.eye(n))<mp.mpf('1e-85'))
    rot=[]
    for j in range(n):
        for i in range(min(j+2,n),j,-1):
            U,a,z=rotation(T,i,j)
            T=U*T
            rot.append((i,a,z))
    signs=[int(mp.nint(T[i,i])) for i in range(n)]
    need(all(abs(x)==1 for x in signs) and len(rot)<=2*n)
    for i,x in enumerate(signs):T[i,i]-=x
    need(mp.norm(T)<mp.mpf('1e-85'))
    return b,signs,rot[::-1]

def run(n,free,p):
    B,u,d,_=design(n,free,p)
    b,sign,rot=factors(n,B,u,d)
    # Internal fractional precision. 1/(1-alpha)=5.
    P=p+(400*n-1).bit_length()
    F=1<<P
    quant=lambda a:int(mp.nint(a*F))
    a=roundq(4*F,5)
    b=[quant(t) for t in b]
    rot=[(i,quant(c),quant(s)) for i,c,s in rot]
    x=[0]*n;past=[];direct=[];err=0;peak=0
    H=1<<(P+48)
    need(sum(map(abs,d[1:]))*4<3*B)
    for j in range(2048):
        g=(1 if j%2 else -1)*(1<<p) if j<512 else (j*739%1021-510)*(1<<p)//512
        v=g<<(P-p)
        x=[roundq(a*t+c*v,F) for t,c in zip(x,b)]
        x=[t*c for t,c in zip(x,sign)]+[0]
        for i,c,s in rot:
            h,k=x[i-1:i+1]
            x[i-1],x[i]=roundq(h*c-k*s,F),roundq(s*h+c*k,F)
        out=x.pop(0)
        peak=max(peak,abs(out),max(map(abs,x)))
        past.insert(0,v<<48)
        new=roundq(sum(i*t for i,t in zip(u,past))-sum(i*t for i,t in zip(d[1:],direct)),B)
        direct.insert(0,new)
        err=max(err,abs((out<<48)-new))
    # The independent reference has <=2 grid units error at P+48 by the
    # denominator bound. Threshold here is one output step at p bits.
    need(err+2 < (H>>p) and peak<16*F)
    print('PASS',n,'free' if free else 'prescribed','bits',p,P,'rotations',len(rot),'2048 absolute errors < 1 output step')
if __name__=='__main__':
    for n,p in [(3,40),(5,80),(7,104),(9,72)]:
        for free in (False,True):run(n,free,p)
