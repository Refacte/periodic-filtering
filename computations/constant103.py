"""Validated transport to the critical fold. See Constant103.md.
Run from the package directory with python-flint 0.9.0 and Python 3.12.
"""
from pathlib import Path
from flint import arb as R, arb_series as P, ctx, acb
import contour100 as tiles
def check(c,*msg):
    if not c: raise ArithmeticError(msg)
jet={}
exec(Path("jet102.py").read_text().split("print('PASS inverse, data")[0],jet)
B=R
alpha,chi,r,rho=[jet[k] for k in ('a','chi','r','rho')]
drift={}
src=Path("drift99.py").read_text().split("print('PASS critical")[0]
check(src.count('prec=290')==src.count('range(110)')==1)
exec(src.replace('prec=290','prec=720').replace('range(110)','range(265)'),drift)
a0=drift["a0"]
ctx.prec=450
check(abs(a0)<2)
resp=-jet["mi"]*jet["rates"]
def physical(k):
    return resp[k,0]*a0+resp[k,1]
rhop=physical(118)
check(abs(rhop)<2)
polys=[[jet[k][j] for j in range(61)] for k in ('h','t')]
variations=[[R(0)]*61 for _ in range(2)]
for k,(i,j) in enumerate(jet["cols"]):variations[i][j]=physical(k)*4**j
def mul(a,b):
    p,q,r,s=a;x,y,z,w=b
    return (p*x+q*z,p*y+q*w,r*x+s*z,r*y+s*w)
def mv(a,b):
    p,q,r,s=a;x,y=b
    return p*x+q*y,r*x+s*y
def inv(a):
    p,q,r,s=a
    det=p*s-q*r
    check(abs(det)>0)
    return s/det,-q/det,-r/det,p/det
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def scale(a,x):return (a*x[0],a*x[1])
def mid(x):return tuple(a.mid() for a in x)
def mag(x):return max(abs(v).upper() for v in x)
def norm(M):return max((abs(M[0])+abs(M[1])).upper(),(abs(M[2])+abs(M[3])).upper())
def ball(a,r):return tuple(x+R(0,r.upper()) for x in a)
def coeffs(xi,p):
    v=d=R(0)
    for c in reversed(p):
        d=d*xi+v
        v=v*xi+c
    return v,d
def coord(y,j):
    # Seven iterations are proposals. The contraction gives the enclosure.
    x=y+j
    u=x.mid()
    for _ in range(7):
        u=(u-(u-rho*u.log()-x.mid())/(1-rho/u)).mid()
    rad=2*abs(u-rho*u.log()-x)
    check(u-rad>25 and x>=20)
    u=u+R(0,rad.upper())
    xi=(-1)**j/u.sqrt()
    frame=tuple(a+b*xi for a,b in zip(jet['P0'],jet['P1']))
    return u,xi,frame
def germ(y,j):
    u,xi,H=coord(y,j)
    hy=1/(1-rho/u)
    hh=(u**2/2-rho*u+rhop*u.log())*hy
    z=[];dy=[];dh=[]
    for p,v in zip(polys,variations):
        a,b=coeffs(xi,p)
        z.append(a)
        dy.append(-b*xi*hy/(2*u))
        dh.append(coeffs(xi,v)[0]-b*xi*hh/(2*u))
    return H,z,dy,dh
# sigma = +1 for the delayed exponential before -r, -1 for the current.
def expdata(X,sigma):
    A,T=X
    w=1+A
    plus=(alpha*(T+w)).exp()
    minus=(alpha*(T-w)).exp()
    e=(plus+minus)/2;b=(plus-minus)/(2*w)
    v=chi+sigma*2-T
    f=e+v*b
    fa=alpha*w*b+v*(alpha*e-b)/w
    ft=alpha*f-b
    da=T*e+w*w*b+v*(T*b+e)+(1-chi**2)*b
    return f,fa,ft,da
def cur(X):
    A,T=X
    f,d,t,z=expdata(X,-1)
    return ((2+chi)*A-(1+A)*T,f),(2+chi-T,-1-A,d,t),((1-chi**2)*A,z)
def delay(X):
    A,T=X
    f,d,t,z=expdata(X,1)
    return ((2-chi)*A+(1+A)*T,-r*f),(2-chi+T,1+A,-r*d,-r*t),(-(1-chi**2)*A,r*(4*f-z))
def proposal(x,j,after):
    C=tiles.init(acb(x.mid()),(-1)**j)
    X=tuple(t.real for t in C)
    G=delay(after)[0]
    for it in range(14):
        F,J,_=cur(X)
        X=mid(sub(X,mv(inv(J),add(F,G))))
        if mag(add(F,G))<R('1e-80'):break
    check(mag(add(cur(X)[0],G))<R('1e-70'),x)
    return X
def reduced(T,G):
    A=(T-G[0])/(2+chi-T)
    return expdata((A,T),-1)[0]+G[1]
def stat(T,G):
    ctx.cap=3
    f=reduced(P([T,1]),G)
    check(f.prec==3)
    return f[0],f[1],2*f[2]
def envelope(T,X,Y,H):
    G,mat,da=delay(X)
    A=(T-G[0])/(2+chi-T)
    _,J,db=cur((A,T))
    def elim(q):return q[1]-J[2]*q[0]/J[0]
    return elim(mv(mat,Y)),elim(add(mv(mat,H),scale(a0,add(da,db))))

# Enclose the already selected real branch. All coarse boxes come
# from the critical solution on the right or the verified tiles.
I=(R(1),R(0),R(0),R(1))
def rough(net,y,j):
    x=y+j
    if j>=19:
        u,xi,H=coord(y,j)
        return H,ball(tuple(coeffs(xi,p)[0] for p in polys),3*R('1e-17')*(36/(x+20))**20)
    tile=tiles.find(net[j,1],acb(x))
    check(tile.k==(-1)**j and x>R(tile.x) and x<R(tile.x)+R(tile.d) and tile.y==0)
    z=(acb(x)-tile.c)/tile.h
    check(abs(z)<R('.82'))
    return I,ball(tuple(tiles.val(z,p).real for p in (tile.A,tile.T)),tile.err)
def start(F,v,err):
    m=mid(v)
    return m,(norm(inv(F))*(mag(sub(v,m))+err)).upper()
def transport(net,y,N):
    x=y+N
    check(x>=100)
    Q,v,dy,dh=germ(y,N)
    decay=(25/x)**30
    X,e=start(Q,v,3*R('1e-25')*x*decay)
    Y,a=start(Q,dy,3*R('1e-19')*x**3*decay)
    H,b=start(Q,dh,3*R('1e-19')*x**3*decay)
    # e,a,b are radii in the current frame.
    twinY=mv(inv(Q),ball(dy,3*R('1e-19')*x**3*decay))
    twinH=mv(inv(Q),ball(dh,3*R('1e-19')*x**3*decay))
    transfers=[]
    product=R(1)
    for j in reversed(range(1,N)):
        Z=proposal(y+j,j,X)
        F,coarse=rough(net,y,j)
        check(mag(sub(Z,coarse))<R('1e-6'),j)
        wide=tuple(q.union(m) for q,m in zip(coarse,Z))
        shifted=ball(X,norm(Q)*e)
        L=inv(mul(cur(wide)[1],F))
        G=mul(L,mul(delay(shifted)[1],Q))
        defect=add(cur(Z)[0],delay(X)[0])
        err=(mag(mv(L,defect))+norm(G)*e).upper()
        check(err<R('1e-8'))
        # The true inputs now have much tighter radii.
        C=ball(Z,norm(F)*err)
        _,J,dc=cur(C)
        _,V,dv=delay(shifted)
        L=inv(mul(J,F))
        gain=norm(mul(L,mul(V,Q)))
        transfers.append((tuple(-z for z in mul(L,mul(V,Q))),mv(L,scale(-a0,add(dc,dv)))))
        product*=gain
        def push(d,t,c):
            source=add(mv(V,d),c)
            midv=mid(scale(-1,mv(inv(J),source)))
            radius=mag(mv(L,add(mv(J,midv),source)))+gain*t
            return midv,radius.upper()
        Y,a=push(Y,a,(R(0),R(0)))
        H,b=push(H,b,scale(a0,add(dc,dv)))
        Q,X,e=F,Z,err
    check(Q==I)
    # Accumulate the two adjoint rows in reverse order, with interval matrices.
    W=I;forcing=(R(0),R(0))
    for M,t in reversed(transfers):
        forcing=add(forcing,mv(W,t))
        W=mul(W,M)
    DY,DH=mv(W,twinY),add(forcing,mv(W,twinH))
    Y,H=ball(Y,a),ball(H,b)
    check(all(q.overlaps(r) for q,r in zip(Y+H,DY+DH)))
    return ball(X,e),Y,H,product,DY,DH
anchor=R("1.821343053479276515829064037730827029239002918018286060")
tc=R("0.8804826911391903795194048216479650217178215470191252743")
def certify(net,N,w):
    y=anchor+R(0,w)
    check(y>R(233)/128 and y<R(233)/128+R('.002'))
    for s in (-1,1):
        x,*_=transport(net,anchor+s*w,N)
        G=delay(x)[0]
        _,_,dd=stat(R('.88')+R(0,'.0021'),G)
        check(dd>2)
        val,dt,_=stat(tc,G)
        check(-s*val>dt**2,(s,val,dt))
    X,Y,H,gain,DY,DH=transport(net,y,N)
    G=delay(X)[0]
    _,_,dd=stat(R('.88')+R(0,'.0021'),G)
    check(dd>2)
    _,dt,_=stat(tc,G)
    check(abs(tc-R('.88'))<R('.002'))
    t=tc+R(0,abs(dt).upper()/2)
    fy,fh=envelope(t,X,Y,H)
    check(fy<R('-.099'))
    slope=-fh/fy
    import psecond103
    K=psecond103.k0-y/4-slope/2
    sy,sh=envelope(t,X,DY,DH)
    Kt=psecond103.k0-y/4+sh/(2*sy)
    check(sy<R('-.099') and Kt.overlaps(K) and slope.overlaps(-sh/sy))
    check(abs(y-R('1.821343053479276515829064037730827029239002918'))<R('1e-46'))
    check(abs(slope-R('-.276238429975419027368281295126049723557'))<R('1e-38'))
    check(abs(K-R('.301495508838883900638210149703336386269'))<R('1e-38'))
    check(abs(Kt-R('.301495508838883900638210149703336386269'))<R('1e-38'))
    check(gain<130000)
    print('PASS length',N,'half-width',w.str(3),'gain product',gain.str(5))
    print('PASS slope',slope.str(44),'K',K.str(44))
    print('PASS adjoint K',Kt.str(43))
    return y,slope,K
def main():
    tiles.setup()
    ctx.prec=405
    net,ns=tiles.cart(1)
    check(sum(ns)==1739)
    tiles.collar(net)
    ctx.prec=450
    t0=certify(net,640,R('1e-48'))
    t1=certify(net,850,R('1e-50'))
    check(all(u.overlaps(v) for u,v in zip(t0,t1)))
    y,slope,K=t1
    b=drift['gamma0']-drift['gamma']/2
    c=rhop+rho/2
    # Coefficients after expanding the square, in descending log degree.
    coeff=(rho**2/8,rho*(b+y)/4-c/2,(b+y)**2/8+K)
    targets=('0.442242507646839355702076024556739996535',
             '0.961080868284426707724891929121518918772',
             '0.591877341361063282457658002216771825443')
    for z,t in zip(coeff,targets):
        check(abs(z-R(t))<R('1e-38'))
        print('PASS coefficient',z.str(42))
if __name__=='__main__':main()
