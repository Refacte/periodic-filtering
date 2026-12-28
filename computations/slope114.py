"""First derivative of the projected horn. Jets have ordinary (unscaled) epsilon coefficients.
Run with python-flint from the edition folder. The analytic proof is in Slope114.md.
"""
from flint import acb as Z, arb as R, acb_series as S, ctx
from prefix113 import initial, require
from fold105 import calc
from harmonic114 import m,compose,root,logeq
import sys
N,H,P,L=5000,39,6,159
def size(z):
    require(z.prec>=2)
    return max(abs(z[0]).upper(),abs(z[1]).upper())
def checktail(z,h,si,a0,out):
    u=root(z[0],h,si)
    u=m(u-(logeq(u,h,si)-z)*(1+h*u)/(1-si/u))
    require(size(logeq(u,h,si)-z)<R('1e-168'))
    require(u[0].imag<-26 and abs(u[0])>4500 and abs(u[1])<R(10)**9)
    # scalar root by contraction, then implicit first coefficient
    bump=R(0,'1e-145')
    u=S([x+Z(bump,bump) for x in u.coeffs()])
    s=1/u.sqrt()
    def val(f):
        y=S([])
        for c in f[::-1]:y=y*s+c
        return y
    return tuple(val(f) for f in out)
def critical(Y,si):
    u=Y
    for j in range(7):u=(u-(u-Y-si*u.log())/(1-si/u)).mid()
    require(abs(u-Y-si*u.log())<R('1e-64') and u.imag<-26)
    return 1/u.sqrt()
def evaluate(j,a,he,si,out):
    h=S([0,1])
    c=1-2/(1+(2*a).exp()); r=(-4*a).exp()
    # Enclose j/3 even at a non-dyadic origin.
    y=Z(2*R(j)/P,-H)
    z=S([y])
    input_chart=checktail(z+N,h,si,a,out)
    A,T=map(m,input_chart)
    require(all(size(x-t)<R('1e-131') for x,t in zip(input_chart,(A,T))),'seed')
    f0=[[w[0] for w in row[:61]] for row in out]
    def branch(i,A,T):
        s=(-1)**i*critical(y+i,si[0])
        for x,row in zip((A,T),f0):
            v=Z(0)
            for t in row[::-1]:v=v*s+t
            require(abs(x[0]-v)<R('1e-15') and abs(x[1])<10**6,'chart',i)
    branch(N,A,T)
    for k in range(N-1,-N-1,-1):
        G=(2-c)*A+(1+A)*T
        F=r*calc(1+A,T,a,c,2)[0]
        T=-T
        for _ in range(9):
            v=2+c-T;w=(2+c-G)/v
            f,fw,ft,_,_=calc(w,T,a,c,-2)
            step=m((f-F)/(ft+fw*w/v))
            T=m(T-step)
            if size(step)<R('1e-79'):break
        A=m((2+c-G)/(2+c-T)-1)
        f=calc(1+A,T,a,c,-2)[0]
        require(max(size((2+c)*A-(1+A)*T+G),size(f-F))<R('1e-131'),'step',k)
        branch(k,A,T)
    s=m(1/root(y-N,h,si).sqrt())
    for _ in range(6):
        t,d=compose(out[1],s)
        s=m(s-(t-T)/d)
    disp=m(logeq(1/(s*s),h,si)-(z-N))
    require(size(disp)<R('1e-47'))
    joined=checktail(z-N+disp,h,si,a,out)
    require(max(size(x-t) for x,t in zip(joined,(A,T)))<R('1e-128'),'join')
    print('PASS offset',j,'/',P,'on the period',flush=True)
    return disp
def main():
    data,out=initial(1,L,R(1))
    ctx.cap=2
    ctx.prec=640
    a,he,si,b,ell,y=(S(x) for x in data)
    out=[[S(q) for q in g] for g in out]
    for row in out:
        require(sum(abs(x[0])*R('.23')**l for l,x in enumerate(row))<1)
        for j in range(2):
            require(sum(abs(x[j])*R('.23')**l for l,x in enumerate(row))<10**6,'weights')
    require(abs(si[1])<2 and abs(a[1])<2 and abs(y[1])<1)
    print("PASS bounded chart and first mesh derivative",flush=True)
    pi=R.pi();i=Z(0,1)
    total=S([])
    for j in range(P):
        total+=evaluate(j,a,he,si,out)*(2*pi*i*j/P).exp()
    total=total*(pi*H).exp()/P
    print('projected',total[0].str(20),total[1].str(20))
    require(abs(total[0]-Z('.1060943454443164712792','.0260907204060988287429'))<R('1e-20'))
    require(abs(total[1]-Z('.04279979591728363','-.08179118527800704'))<R('1e-16'))
    # include the proved analytic projection error and the independent stationary enclosure
    err=Z(R(0,'1e-11'),R(0,'1e-11'))
    cm=S([x+err for x in total.coeffs()[:2]])
    cp=S([x.conjugate() for x in cm.coeffs()])
    y=S([x+err for x in y.coeffs()[:2]])
    A=2*pi**2
    adj=S([-R(1)/2,-R(1)/12])
    left=he*(A*(si+adj)).exp()*cp*((pi*i*y).exp()+pi*i*cm)/2
    right=-he*(-A*adj).exp()*cm*(-pi*i*y).exp()/2
    for name,z in [('negative',left),('positive',right)]:
        print(name,'relative derivative',(z[1].imag/z[0].imag).str(13))
    s=left[1].imag/left[0].imag
    require(R('-29.26')<s<R('-29.24'),s)
    print("PASS negative endpoint first relative correction > 2.48 at orders 233 and 234")
    require(-A*s/232>R('2.48'))
if __name__=='__main__':main()
