"""A verified example for logarithmic contraction. Run with assertions enabled.
Requires mpmath, python-flint and the matching proposal narrow.json.
B is the fixed first height in each prefix probe, two cells after
the compression interface. r includes one extra pair. The perturbation
at local index 2*r-2 is the unknown incoming error at the interface.
"""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent
from gap import prepare,ball,check,constants,signs,arb,ctx
from mpmath import mp
if not __debug__:raise RuntimeError('enable assertions')

def propose(poles,b,r,y,sgn):
    # Untrusted. Variables use root distances on the two sides of an even site.
    mp.dps=66
    m=mp.mpf
    rows=[(m(t),m(a)*mp.power(2,k)*mp.exp(-m(t)*b+m('.001')*b)) for t,a,k in poles]
    def mom(j):return sum(a*mp.exp(-t*j)*(1-(1+t)*mp.exp(-t))/t**2 for t,a in rows)
    def V(j,s):return sum(a*mp.exp(-t*j)*(mp.expm1(t*s)-t*s)/t**2 for t,a in rows)
    def roots(j,x,z):
        vals=[]
        for i in (0,1):
            w=m(0)
            val=x if not i else z
            der=(z-x-sum(a*mp.exp(-t*j)*(t-1+mp.exp(-t))/t**2 for t,a in rows) if not i else x-z-mom(j))
            for _ in range(6):
                v=w if i else -w
                slope=der+sum(a*mp.exp(-t*(j+i))*mp.expm1(t*v)/t for t,a in rows)*(1 if i else -1)
                w-=(val+der*w+V(j+i,v))/slope
            vals.append(w)
        return vals
    ev=list(range(1-2*r,0,2))
    del0=m('1e-20')*sgn
    u=-1-2*r
    first=2*mom(u+1)/mom(u)
    err=m('3.001')*mom(-2)/mom(-3)*m('.6')**(r-1)
    a={j:(first/13)**(m(1)/3) for j in ev}
    inc={j:first for j in ev}
    for _ in range(40):
        xx={0:m(y)}
        rt={}
        for j in ev:
            # low odd height needs negative gradient, high even positive
            t=a[j]
            c=mp.sqrt(t*t-inc[j]-del0-(sgn*err if j==-1 else 0))
            rt[j-1]=[1-t,c]
            slope=(V(j,t)-V(j,c))/(t-c)
            xx[j]=c*slope-V(j,c)
            xx[j-1]=xx[j]+mom(j-1)-slope
        for j in ev:
            rt[j]=t,e=roots(j,xx[j],xx[j+1])
            u0,c=rt[j-1]
            ratio=((1-u0-c)*(1+u0-c)+del0)/(t*(2-t)+e*e)
            a[j]*=ratio**(m(1)/3)
            if j< -1:inc[j+2]=t*t+e*(2-e)
    return [mp.nstr(xx[j],59) for j in range(-2*r,0)],[[mp.nstr(v,59) for v in rt[j]] for j in range(-2*r,0)]

def certify(rows,rho,b,r,terminal,trials):
    h=b-1;u=h-2*r
    assert h%2==0 and r>0 and u>=0
    assert r>=2 and 2400*rho(h-1)<1
    err=3*rho(h-2)*ball('3/5')**(r-1)
    unit=rows[0][1]*(-rows[0][0]*b).exp()
    cur=[(t,a*(-t*(u+1)).exp()/unit,c*(-t*(u+1)).exp()/unit) for t,a,c in rows]
    K,_,M,_=constants(cur,2*r)
    def inspect(xs,rr,sgn):
        x=[ball(z) for z in xs]+[ball(terminal)]
        assert len(x)==2*r+1 and len(rr)==2*r and all(z>0 for z in x)
        inc=2*rho(u)
        for j in range(2*r):
            def value(v):
                return x[j]*(1-v)+x[j+1]*v+sum(c*((-t*v).expm1()-v*q) for t,c,q in K[j])
            t,e=map(ball,rr[j])
            off=ball("1e-34")
            assert t>off and e>off and t+e+2*off<1
            assert value(t-off)>0 and value(t+off)<0
            assert value(1-e+off)>0 and value(1-e-off)<0
            t=(t-off).union(t+off);e=(e-off).union(e+off)
            g=inc+t*(2-t)+e**2-1+(sgn*err if j==2*r-2 else 0)
            assert (-1)**j*sgn*g<0,(j,g)
            inc=t*t+e*(2-e)
        return x,inc
    one,hi=inspect(*trials[0],1)
    two,lo=inspect(*trials[1],-1)
    assert all(((-1)**j)*(two[j]-one[j])>0 for j in range(2*r))
    # Last free knot has odd local index. High in the first trial.
    # All even constraints are kept, including those outside the screened set.
    for j in range(1,2*r,2):
        assert M[j]+2*two[j]-two[j-1]-two[j+1]>0,(j,M[j]+2*two[j]-two[j-1]-two[j+1])
    return hi.union(lo),err

p=[['.001',1,0],[13,1,18743180076]]
B=999444759
def suffix(rows,kept,w,values,err):
    # This example has one possible positive depth in the open interval.
    b=w['start']; n=w['length']
    assert n>=5 and [i-b for i in kept if b<=i<=b+n]==[1]
    assert w['active']==[1] and w['tail']=='slow'
    unit=rows[0][1]*(-rows[0][0]*b).exp()
    cur=[(t,a*(-t*b).exp()/unit,c*(-t*b).exp()/unit) for t,a,c in rows]
    K,m,M,p=constants(cur,n)
    assert p[n]>ball('.98')*p[n-4]
    free=[0]+list(range(2,n+1))
    lo,hi={},{}
    for j in free[:-1]:
        lo[j],hi[j]=map(ball,w['bounds'][str(j)])
        assert lo[j].is_finite() and hi[j].is_finite() and lo[j]<hi[j]
    lo[n],hi[n]=arb(0),ball('.16')*p[n]
    def grad(x,size=n):
        x[1]=(x[0]+x[2]-M[1])/2
        ab=[signs(K[j],x[j],x[j+1],151) for j in range(size)]
        return [ab[0][0]]+[ab[j-1][1]+ab[j][0] for j in range(1,size)]
    for k in [0,1]:
        g=grad({j:(hi if (i+k)%2 else lo)[j] for i,j in enumerate(free)})
        g[0]+=values[k]-ball('1/2')
        g[0]+=g[1]/2
        g[2]+=g[1]/2
        for i,j in enumerate(free[:-1]):
            assert (-1)**(i+k)*g[j]<0,(k,j,g[j])
    a,z=grad(lo,2)[1]/2,grad(hi,2)[1]/2
    assert a>0 and z>0
    return a.union(z)


def test():
    ctx.prec=int(sys.argv[1]) if len(sys.argv)>1 else 368
    rows,rho,_,sc=prepare(p)
    w=json.loads((D/'narrow.json').read_text())
    assert w['start']==B and sc['retained']==[B+1]
    r=15
    assert rho(B-5)>ball('2e-6')  # violates the older Q <= 1e-6 condition
    vals=[]
    for y in w['bounds']['0']:
        trials=[propose(p,B,r,y,k) for k in (1,-1)]
        val,err=certify(rows,rho,B,r,y,trials)
        print(y,val.str(20),err.str(8))
        assert err<ball('5.32e-9')
        from copy import deepcopy
        for index in [0,1]:
            bad=deepcopy(trials)
            if index==0:bad[0][0][0]='1'
            else:bad[1][1][0][0]='.5'
            try:certify(rows,rho,B,r,y,bad)
            except AssertionError:pass
            else:raise RuntimeError('accepted a corrupted bracket')
        vals.append(val)
    v=suffix(rows,sc['retained'],w,vals,err)
    assert v>ball('.00060697') and v<ball('.00060703')
    print('PASS 14 pairs, two more cells, 36-cell suffix, four corruptions rejected',v.str(25))
if __name__=='__main__':test()
