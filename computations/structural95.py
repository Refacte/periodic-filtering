from orders94 import *
from amplitude93 import sqrt
from math import prod
def det(A):
    A=[r[:] for r in A]
    p=1;sg=1
    for i in range(len(A)-1):
        if not A[i][i]:
            j=next((j for j in range(i+1,len(A)) if A[j][i]),None)
            if j is None:return 0
            A[i],A[j]=A[j],A[i];sg=-sg
        for row in A[i+1:]:
            for k in range(i+1,len(A)):
                row[k],rem=divmod(A[i][i]*row[k]-row[i]*A[i][k],p)
                need(not rem)
        p=A[i][i]
    return sg*A[-1][-1]

def certificate(Z,B,d):
    n=d+1; ix=range(n); T=S*1000**(2*d)
    M=[[Z[B+i+j].mid()*563**(i+j)*1000**(2*d-i-j) for j in ix] for i in ix]
    delta=det(M);need(delta!=0)
    adj=[[(-1)**(i+j)*det([[M[a][b] for b in ix if b!=i]
                 for a in ix if a!=j]) for j in ix] for i in ix]
    for i in ix:
        for j in ix:
            need(sum(adj[i][k]*M[k][j] for k in ix)==(i==j)*delta)
    scale=F(T,delta)**2
    V=scale*sum(x*x for row in adj for x in row)
    need(V==invnorm(Z,B,d))
    return scale*sum(sum(map(abs,row))**2 for row in adj)

def modal(m,X,Y,q,z,N,d):
    B=N-d; ts=[z**k for k in range(d)]
    # Apply the Lagrange basis to forward differences at B.
    amps=[]
    for j,t in enumerate(ts):
        seq=[x-q for x in Y[B:N]]
        for k,v in enumerate(ts):
            if j!=k:seq=[b-v*a for a,b in zip(seq,seq[1:])]
        amps.append(seq[0]/prod(t-v for k,v in enumerate(ts) if k!=j))
    lt(sum(mag(a) for a in amps), R(1,1000))
    H=Y[:N]+[q+sum(a*(t**(i-B)) for t,a in zip(ts,amps)) for i in range(N,185)]
    u=[a-b for a,b in zip(H,X)]
    for e in u:lt(mag(e),R(1,10**12))
    for h in H[1:]:within(h,R(5,100),R(13,100))
    value=R(0)
    for i in range(184):
        _,_,_,a,b=m.cell(X[i].pad(S//10**12) if i else R(0),
                          X[i+1].pad(S//10**12))
        for t,sign in ((a,-1),(b,1)):
            slope=sign*m.slope(t)
            pos(slope)
            value+=m.p[i]*mag((1-t)*u[i]+m.r*t*u[i+1])**2/slope
    return m.L*(value+4*m.p[184]/(1-m.r))

orbit()
row=json.loads(Path('proposals93.json').read_text())[0]
L=read(row['lambda']).pad(S//10**85)
m=Model(L);r=m.r
z=-1/(1+sqrt(1-r))
l=1/(2*(1+sqrt(r)))
q=m.c-m.c*expneg(L*l)/(1-l+r*l)
within(q,R(86,1000),R(87,1000));within(z,-R(55,100),-R(54,100))
Y=[R(0)]+[read(v) for v in row['ref'][:183]]+[q]
X=[R(0)]+[y.pad(S//10**48) for y in Y[1:]]
integer_bounds(m,X)
Z=[m.c-x for x in X]
for v in Z:need(v.h-v.l<=3*S//10**48)
for N in (24,25):
    p=[L*t for t in m.p]
    # Weighted determinant exclusion, accumulating repeated indices.
    eps=R(1,10**6)
    scalar=F(6,5)*F(p[N+1].l,S)*F(1,10**12)
    for B in range(N):
        defect=(Z[N]*Z[B+1]-Z[B]*Z[N+1])**2
        pos(defect)
        c={}
        for j,k in [(N,B+1),(B+1,N),(B,N+1),(N+1,B)]:
            if j:c[j]=c.get(j,R(0))+mag(Z[k])+eps
        norm=sum(c[j]**2/p[j] for j in c)
        scalar=min(scalar,F(6,5)*F(defect.l,norm.h))
    need(scalar>({24:F(34,10**28),25:F(32,10**29)}[N]))
    print('PASS scalar lower',N)
    last=scalar
    bounds={24:[F(121,10**14),F(367,10**11),F(812,10**10),F(164,10**6),F(97,1000)],
            25:[F(361,10**15),F(110,10**11),F(244,10**10),F(490,10**7),F(29,1000)]}
    for d in range(2,7):
        B=N-d
        U=modal(m,X,Y,q,z,N,d)
        K=certificate(Z,B,d)
        loB=F(p[B].l,S)
        lower=F(19,20)*F(6,5)*loB/K
        need(lower<F(p[N+d].l,S)*F(1,100*50000**2))
        need(K*(F(103,100)*lower*F(5,6)/loB+
                35*F(2,10**48)**2/(1-F(563,1000)**2))<1)
        if d==6:
            need(F(U.h,S)<{24:F(148,10**83),25:F(342,10**87)}[N])
        bound=bounds[N][d-2]
        need(F(U.h,S)<bound*last)
        print('PASS',N,d,'ratio below',bound)
        last=lower
