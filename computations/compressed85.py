'''Physical integer-grid quintic assembly. Certified enclosures without an LP dependency.
All quantities entering the bounds use rational interval arithmetic. Floating
proposals may be supplied externally. Shifted risks exclude the additive D/2.
'''
from fractions import Fraction as F
from functools import lru_cache
from dense80 import profile,clip,mid,read_bank,check,parse,box,Box,bits,swift,norm
from math import ceil

def rounded(x,p):
    t=1<<p
    return Box(F(x.l*t//1,t),-F((-x.r*t)//1,t))

def plus(x):return Box(max(0,x.l),max(0,x.r))

def total(xs):return sum(xs,Box(0))

def meet(x,y):
    return Box(max(x.l,y.l),min(x.r,y.r))

def mesh(L,k,method='scaled',K=None):
    # Return the ages and the cutoff of each mode. For the original
    # rule, a uniform cutoff with no subtraction is used.
    L=tuple(map(parse,L))
    check(L and all(l>0 for l in L) and isinstance(k,int) and k>=2)
    K=max(40,2*k*k) if K is None else K
    check(isinstance(K,int) and K>=4)
    if method=='original':
        N=ceil(F((k**4-1).bit_length())/min(L))
        nodes=[0]
        while nodes[-1]<N:
            a=nodes[-1]
            nodes.append(min(N,a+max(1,a//(k*k))))
        return nodes,[N]*len(L)
    check(method=='scaled')
    nodes={0};ends=[]
    for l in L:
        d=l/(1+l)
        nodes.update(j//((K-j)*d) for j in range(1,K))
        ends.append((K-1)//d)
    return sorted(nodes),ends

class Cell:
    # Fixed cells B_i(t) with Q_l,Q_r and curvature A_i exp(-lambda_i t).
    # Use interval interpolation plus exact primitive and derivative bounds.
    def __init__(self,L,A,Q,R,p,E):
        self.L=L;self.A=A;self.Q=Q;self.R=R;self.p=p
        self.r=[E(l) for l in L]
        self.E=E
        self.T=1<<p
        self.points=lru_cache(50000)(self.at)
    def ints(self,x):
        return (x.l*self.T//1,-((-x.r*self.T)//1))
    def at(self,t):
        t=F(t)
        rows=[]
        for l,a,q,y,r in zip(self.L,self.A,self.Q,self.R,self.r):
            e=self.E(l*t)
            v=(1-r)
            k=q+(y-q)*t+a*((e-1)+v*t)/(l*l)
            d=(y-q)+a*(v-e*l)/(l*l)
            h=q*t+(y-q)*(t*t/2)+a*((1-e)/l-t+v*(t*t/2))/(l*l)
            rows.append([self.ints(x) for x in (k,d,h)])
        return rows
    def area(self,weights,depth):
        # Nonnegative weights. Integer products have common scale T^2.
        w=[self.ints(x) for x in weights]
        check(all(a>=0 for a,b in w) and len(w)==len(self.L))
        T=self.T
        def sample(t):
            v=[0]*6
            for (a,b),row in zip(w,self.points(t)):
                for i,(l,r) in enumerate(row):
                    v[2*i]+=l*(a if l>=0 else b)
                    v[2*i+1]+=r*(b if r>=0 else a)
            return v
        def bound(a,b,x,y,d):
            # Convexity certifies signs on entire panels. Opposite signs or
            # unresolved tangencies use a chord upper bound and signed lower.
            l=y[4]-x[5];r=y[5]-x[4]
            if x[1]<=0 and y[1]<=0:return -r,-l
            den=1<<(depth-d)
            if x[0]*den+x[2]>=0 and x[0]>=0 or y[0]*den-y[3]>=0 and y[0]>=0:
                return l,r
            lo=max(0,l,-r)
            top=-l+(max(0,x[1])+max(0,y[1])+den-1)//den
            if d<=0 or top-lo<=T*1024:return lo,top
            m=(a+b)/2
            u=sample(m)
            i,j=bound(a,m,x,u,d-1);f,g=bound(m,b,u,y,d-1)
            return i+f,j+g
        u,v=bound(F(0),F(1),sample(0),sample(1),depth)
        return Box(F(max(0,u),T*T),F(v,T*T))

def velocity(active,j,k):
    if not active:return F(0)
    l0=min(l for c,l in active)
    high=max(l for c,l in active)
    floor=sum(c*l for c,l in active if l==l0)
    precision=max(170,90+bits(k**4*high**2/floor))
    def factor(l):
        return F(1) if l==l0 else mid(swift(box((l-l0)*j),precision))
    w=[c*l*factor(l) for c,l in active]
    speed=-sum(v*l for v,(c,l) in zip(w,active))/(16*sum(w))
    T=1<<max(64,2+bits(k**4))
    return max(-F(1,8),F(round(speed*T),T))

def certify(record,method='scaled',K=None,p=None,depth=15):
    k=record['k'];check(isinstance(k,int) and k>=2)
    D=parse(record['D']);Dp=clip(D)
    bank=read_bank(record['bank']);L=[l for c,l in bank];n=len(L)
    M=5*k+2;m=4*k-1
    P=[[parse(z) for z in x] for x in record['heights']]
    check(len(P)==n+1 and len(P[0])==5*k+1 and all(len(y)==k+2 for y in P[1:]))
    check(all(y[0]==y[-1]==0 for y in P))
    prefix=[(parse(z),parse(u)) for z,u in record['states']]
    check(len(prefix)==m+1 and prefix[-1][0]==0 and abs(prefix[-1][1])<=F(1,8))
    check(all(-Dp<=z<=0 for z,u in prefix))
    check(isinstance(depth,int) and 0<=depth<=32)
    if p is None:p=126+bits(1+max(L)**2+D)+bits(1+1/min(L)**4)
    check(isinstance(p,int) and p>=64)
    @lru_cache(64000)
    def E(x):
        if x==0:return Box(1)
        return swift(box(x),p)
    def cut(x):return rounded(x,p)
    R=[E(l) for l in L]
    check(all(r.r<1 for r in R))
    def amp(j):return [c*l*E(l*j) for c,l in bank]
    def qi(i,j):
        return cut(total(c*E(l*(j-a))*P[i+1][a-4*k]
                         for a in range(4*k,min(j,5*k+1)+1)
                         for c,l in [bank[i]]))
    # Assemble heights exactly before imposing absolute values. These
    # prescribe the affine-exact physical filter by discrete slope jumps.
    Q=[cut(box(P[0][j] if j<=5*k else 0)+total(qi(i,j) for i in range(n)))
       for j in range(M+1)]
    check(Q[0].l==Q[0].r==0)
    def hats(l,r,a):
        # A times integrals of (1-t)e^-lt and t e^-lt.
        return (cut(a*(l-1+r)/(l*l)),cut(a*(1-r*(1+l))/(l*l)))
    earlier=Box(0);prev=Box(0);negative=Box(0)
    for j in range(M):
        A=amp(j)
        B=Cell(L,A,[Q[j]]+[Box(0)]*(n-1),[Q[j+1]]+[Box(0)]*(n-1),p,E)
        area=B.area([Box(1)]*n,depth)
        left,right=zip(*(hats(l,r,a) for l,r,a in zip(L,R,A)))
        beta=prev+total(left)+Q[j]-Q[j+1]
        prev=cut(total(right)+Q[j+1]-Q[j])
        negative+=plus(-beta)
        earlier+=area+D*plus(-beta)
    A=amp(M)
    Y=[qi(i,M) for i in range(n)]
    B=Cell(L,A,Y,[cut(y*r) for y,r in zip(Y,R)],p,E)
    tap=[];envelope=[]
    for i,(l,r,a,y) in enumerate(zip(L,R,A,Y)):
        # Previous height and curvature are recomputed at M-1. No division
        # by a tiny physical translation multiplier is required.
        yp=qi(i,M-1)
        meet(y,yp*r)
        b=cut(hats(l,r,a)[0]+hats(l,r,amp(M-1)[i])[1]+2*y-yp-r*y)
        tap.append(b)
        envelope.append(norm(y)+a.r/8+Dp*norm(b))
    def cost(w):
        return cut(B.area(w,depth)+Dp*plus(-total(x*y for x,y in zip(w,tap))))
    every=[cut(1/(1-r)) for r in R]
    mode=[cost([Box(int(i==j)) for j in range(n)]) for i in range(n)]
    sep=total(x*y for x,y in zip(mode,every))
    merged=cost(every)
    nodes,ends=mesh(L,k,method,K)
    N=nodes[-1]
    Z=[E(l*t) for l,t in zip(L,ends)]
    clamp=method=='scaled'
    def weights(a):
        return [Box(0) if clamp and a>=t else plus(E(l*a)-z) if clamp else E(l*a)
                for l,t,z in zip(L,ends,Z)]
    def shifted(w):return cost(w)+total(x*y for x,y in zip(w,envelope))
    # Residual per pole after subtracting the cutoff value includes the
    # resulting plateau on 0,...,N_i-1. The slope test never uses a
    # sign assumption on the taps.
    residual=[cut(z*(a+(t if clamp else 0))) for z,a,t in zip(Z,every,ends)]
    rem=total(x*y for x,y in zip(residual,mode))
    chord=rem.r
    left=shifted(weights(0))
    plain=rem.r
    summed=F(0)
    for a,b in zip(nodes,nodes[1:]):
        s=b-a
        right=shifted(weights(b))
        mass=[Box(0) if a>=t else plus(E(l*a)*(1-E(l*s))*d-(s*z if clamp else 0))
              for t,l,z,d in zip(ends,L,Z,every)]
        # Jensen lower bound on the FULL physical modes, including expired ones.
        exactmass=[plus(E(l*a)*(1-E(l*s))*d) for l,d in zip(L,every)]
        summed+=cost(exactmass).l
        # Each active bin ends at or before all its active cutoffs.
        charge=total(x*y for x,y in zip(mass,envelope))
        val=F(s+1,2)*left.r+F(s-1,2)*right.r-charge.l
        tri=total(x*y for x,y in zip(mass,mode)).r
        check(val>=0)
        chord+=min(val,tri);plain+=val
        left=right
    wide=(D-Dp)*total(x*plus(-y) for x,y in zip(every,tap))
    high=earlier.r+min(chord,sep.r)+wide.r
    summed+=cost([E(l*N)*d for l,d in zip(L,every)]).l
    low=earlier.l+max(merged.l,summed)
    check(low<=high)
    # Clipped feasible prefix with two prescribed terminal traces.
    @lru_cache(4096)
    def switches(z,u,y,v):
        return profile(F(1),z,u,y,v)
    @lru_cache(16384)
    def reward(l,z,u,y,v):
        a,b=switches(z,u,y,v)
        return cut(box(z+u/l)-E(l)*(y+v/l)+(1-E(l)-2*(E(l*a)-E(l*b)))/(l*l))
    def at(j,U,V):
        return cut(total(c*E(l*j)*reward(l,*U,*V) for c,l in bank))
    def speed(j,age=-1):
        active=[(c,l) for (c,l),t in zip(bank,ends) if t>age]
        return velocity(active,j,k)
    reward0=total(at(j,U,V) for j,(U,V) in enumerate(zip(prefix,prefix[1:])))
    # Optional continuous dual with a free right height. Terminal sample
    # is zero. Subtract its price times the actual terminal velocity.
    prefix_gap=None
    if 'prices' in record.get('LP',{}):
        q=list(map(parse,record['LP']['prices']))
        check(len(q)==m+1 and q[0]==0)
        up=-q[-1]*prefix[-1][1]
        prev=Box(0)
        for j in range(m):
            A=amp(j)
            v=[Box(0)]*(n-1)
            cell=Cell(L,A,[box(q[j])]+v,[box(q[j+1])]+v,p,E)
            left,right=zip(*(hats(l,r,a) for l,r,a in zip(L,R,A)))
            tap0=prev+total(left)+q[j]-q[j+1]
            prev=total(right)+q[j+1]-q[j]
            up+=cell.area([Box(1)]*n,depth).r+Dp*plus(-tap0).r
        prefix_gap=up-reward0.l
        check(prefix_gap>=0)
    speeds=[(F(0),speed(M+a,a)) for a in nodes]
    check(speeds[-1]==(0,0))
    bridge=prefix[-1:]+[(F(0),speed(i)) for i in range(m+1,M)]+speeds[:1]
    reward0+=total(at(m+j,U,V) for j,(U,V) in enumerate(zip(bridge,bridge[1:])))
    for a,b,U,V in zip(nodes,nodes[1:],speeds,speeds[1:]):
        s=b-a
        if s>1:
            reward0+=cut(total(c*E(l*(M+a))*(1-E(l*(s-1)))*d*reward(l,*U,*U)
                         for (c,l),d in zip(bank,every)))
        reward0+=at(M+b-1,U,V)
    rest=total(c*E(l*(M+N))*d*reward(l,F(0),F(0),F(0),F(0))
               for (c,l),d in zip(bank,every))
    reward0+=rest
    lower=max(0,reward0.l,max(c*l*min(F(1,4),1/l)**3/18 for c,l in bank))
    check(lower<=high)
    return dict(Rlower=lower,Hlower=low,Hupper=high,excess=high/lower-1,
                bins=len(nodes)-1,horizon=N,p=p,depth=depth,unmixed=earlier.r+sep.r+wide.r,
                chord=earlier.r+plain+wide.r,prefix_negative=negative,tail_taps=tap,
                terminal=prefix[-1][1],reward=reward0,prefix_gap=prefix_gap)
