'''Directed proof of the orbit amplitude logarithmic derivative at the tie.
Run python -B -S amplitude93.py. Requires only finite93.py and proposals93.json.
The candidate prefix is untrusted. See Amplitude93.md for the analytic bounds.
'''
from pathlib import Path
from math import isqrt
import json
from finite93 import S,I,R,mag,lo,hi,pos,lt,within,need,read,expneg,Model,threshold

def sqrt(x):
    pos(x)
    return I(isqrt(x.l*S),isqrt(x.h*S)+1)

def proof():
    data=json.loads(Path(__file__).with_name('proposals93.json').read_text(encoding='utf8'))[0]
    need(data['N']==24 and data['kind']=='tie' and len(data['ref'])==184)
    L=read(data['lambda']).pad(S//10**85)
    pos(threshold(lo(L)));pos(-threshold(hi(L)))
    model=Model(L)
    r,c=model.r,model.c
    s=expneg(L/2)
    l=1/(2*(1+s))
    dl=s/(4*(1+s)**2)
    F=1-(1-r)*l
    A=c*expneg(L*l)/F
    dA=A*(-2/L-l-L*dl+(r*l+(1-r)*dl)/F)
    q=c-A
    dq=-2*c/L-dA
    within(A,R(0),R(1));lt(mag(dA),R(2))
    within(q,R(8,100),R(9,100))
    # Stationary coefficients and full-rate derivatives.
    a=b=da=db=R(0)
    for u,sign in ((l,-1),(l+R(1,2),1)):
        E=expneg(L*u)
        k=(1-r)*A-E/L
        dk=r*A+(1-r)*dA+E*((u+L*dl)/L+1/L**2)
        w=2*sign/k
        pos(w)
        p=u*(1-u);g=(1-u)**2+r*u**2
        a+=w*p;b+=w*g
        da+=w*((1-2*u)*dl-p*dk/k)
        db+=w*(2*(r*u-1+u)*dl-r*u*u-g*dk/k)
    mu=2*a/(b+sqrt(b*b-4*r*a*a))
    eta=(-r*mu-(db-b*da/a)/a)/(1/mu-r*mu)
    within(mu,R(1,2),R(3,5));lt(mag(eta*mu),R(1))

    # Rows (a,b,c,f,g) at X. Here f is the fixed-height rate derivative
    # of G, and g its residual. Each entry encloses the entire input box.
    def cell(x,y):
        _,left,right,u,v=model.cell(x,y)
        t1=t2=t3=dl0=dr0=R(0)
        for t,sign in ((u,-1),(v,1)):
            slope=model.slope(t)
            lt(R(1,20),sign*slope)
            w=2*sign/slope
            et=expneg(L*t)
            dK=2*c/L*(1-t+r*t-et)-r*t*(y-c)-c*t*et
            t1+=w*(1-t)**2
            t2+=w*t*(1-t)
            t3+=w*r*t*t
            dl0+=w*(1-t)*dK
            dr0+=w*t*dK
        return (t1,r*t2,dl0,left),(t3,t2,dr0,right),u,v
    def rows(X):
        right=cell(X[0],X[1])[1]
        R0=[None]
        for i in range(1,len(X)-1):
            left,new,_,_=cell(X[i],X[i+1])
            aa=right[1] if i>1 else R(0)
            bb=right[0]+left[0]
            cc=left[1]
            if i>1:pos(aa)
            pos(cc)
            lt(bb,R(16));lt(R(3),bb-aa-cc)
            R0.append((aa,bb,cc,right[2]+left[2],right[3]+left[3]))
            right=new
        return R0
    # Constant from site 184, so row 185 represents every later row.
    Y=[R(0)]+[read(v) for v in data['ref'][:183]]+[q]*3
    for y in Y[1:]:within(y,R(5,100),R(15,100))
    X=[R(0)]+[y.pad(S//10**48) for y in Y[1:]]
    base=rows(Y);box=rows(X)
    for row in base[1:]:lt(mag(row[4]),R(1,10**48))
    # Any approximate sensitivity vector is allowed. Propose one by
    # eliminating first 183 rows with the terminal height derivative dq.
    B=183
    d=[R(0)]*(B+1)
    f=[R(0)]*(B+1)
    for i in range(1,B+1):
        aa,bb,cc,rhs,_=base[i]
        den=bb-aa*d[i-1]
        pos(den)
        d[i]=cc/den
        f[i]=(-rhs-aa*f[i-1])/den
    V=[R(0)]*(B+1)+[dq]*3
    for i in range(B,0,-1):
        V[i]=I((f[i]-d[i]*V[i+1]).mid())
    for i,(aa,bb,cc,rhs,_) in enumerate(box[1:],1):
        err=mag(aa*V[i-1]+bb*V[i]+cc*V[i+1]+rhs)
        lt(err,R(3,10**43),'sensitivity',i)
    J=100
    y=X[J]-q
    dy=V[J].pad(S//10**43)-dq
    within(-y,R(39,10**29),R(4,10**28))
    lt(mag(dy),R(2,10**26))
    for z in X[J:]:
        lt(mag(z-q),R(4,10**28))

    # Local box at the stationary end for the tail estimates.
    Z=q.pad(S//10**12)
    L0,R0,u,v=cell(Z,Z)
    for t,sign in ((u,-1),(v,1)):
        lt(R(1,10),sign*model.slope(t))
    within(R0[1],R(54,10),R(56,10))
    within(L0[0]+R0[0],R(109,10),R(11))
    within(L0[1],R(17,10),R(18,10))
    slopeJ=dy/y-J*eta
    return slopeJ.pad(S//10**15)
if __name__=='__main__':
    x=proof()
    n=10**15
    need(-317546388307686*S<x.l*n and x.h*n<-317546388307683*S)
    print('PASS threshold and mixed cells, including fixed origin')
    print('PASS uniform height error < 1e-48 and sensitivity error < 1e-43')
    print('PASS site 100 and stationary tail rectangle')
    print("PASS -317546388307686 < 10^15 A'/A < -317546388307683")
