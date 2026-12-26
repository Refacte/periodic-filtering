"""Five cyclic inequalities for 291/250 <= lambda <= 13/10.
See Global-review102.md. The verification uses no optimization or float data.
Run alongside jets97.py and extend98.py with Python 3.12 and python-flint 0.9.
"""
from math import factorial
from itertools import combinations_with_replacement
import extend98 as old
from jets97 import D, T, P, need, ball

def hull(vals):
    vals=list(vals)
    return min(v.lower() for v in vals).union(max(v.upper() for v in vals))

def certify(p, r, unit):
    L,U,M=D(500)/1000,D(980)/1000,D(275)/100
    N=16
    Nold,Lold,Uold=old.N, old.L, old.U
    old.N,old.L,old.U=N,D(0),D(1)
    try:
        rate=T(P([D(p+r)/(2*unit),D(r-p)/(2*unit)]))
        z,a,b=old.initial(rate)
    finally:
        old.N,old.L,old.U=Nold,Lold,Uold
    a2=[D(0),D(0)]+[sum(a[i]*a[m-i] for i in range(1,m)) for m in range(2,N+1)]
    for m in range(2,N+1):
        need(a2[m]>0 and a2[m]<(M if m>2 else D(500)/100)*a[m])
    need(all(L<x<U for x in b[5:]))
    alpha=rate.value()/4
    need(alpha>0 and alpha<D(34)/100)
    chi=alpha.tanh()
    mu=abs(z).upper()
    need(mu<1)
    u=(-4*alpha).exp()
    def Q(i):
        x=ball*mu**i
        return 2+chi+4*x/(1-x)
    q=Q(N+1)
    need(q>U)
    x=ball*mu**(N+1)
    k=2-chi+4*u*x/(1-u*x)
    S=[sum(alpha**h/(factorial(h)*(h+j+1)) for h in range(j%2,38,2))
       +ball*D(2)/(2**38*factorial(38)) for j in range(15)]
    g=S[0]-k*S[1]
    eta=(k*S[0]-S[1])/g
    need(k>0 and g>0 and q*eta>1)
    def d(xs):
        m=len(xs)
        e=[D(1)]+[D(0)]*m
        for t in xs:
            for j in range(m,0,-1):
                e[j]+=t*e[j-1]
        return alpha**(m-2)/(factorial(m)*g)*sum(e[j]*(
            (alpha.cosh() if (m-j)%2==0 else alpha.sinh())-(j+alpha*k)*S[m-j]) for j in range(m+1))
    lo=min([L.lower()]+[x.lower() for x in b[1:]])
    hi=max([U.upper()]+[x.upper() for x in b[1:]])
    need(lo>0 and hi<1)
    ratio=2*alpha*M*11/100
    need(ratio<1)
    err=ball*(alpha*M)**12*32768*alpha.exp()*(16+alpha*k)/(g*factorial(15)*(1-ratio))
    for m in range(14,3,-1):
        vals=hull(d([lo]*i+[hi]*(m-i)) for i in range(m+1))
        err+=vals.union(D(0))*M**(m-3)
    e4=err
    emin,emax=-D(128)/1000,D(340)/1000
    e3=emin.union(emax)

    def coeff(m):
        zeta=z**m
        Qm=2+chi+4*zeta/(1-zeta)
        km=2-chi+4*u*zeta/(1-u*zeta)
        gm=S[0]-km*S[1]
        em=(km*S[0]-S[1])/gm
        need(gm>0 and em*Qm>1)
        c0=(alpha.cosh()-alpha*km*S[2])/(2*gm)
        c1=(alpha.sinh()-(1+alpha*km)*S[1])/(2*gm)
        c2=(alpha.cosh()-(2+alpha*km)*S[0])/(2*gm)
        def dm(x,y):
            return c0+c1*(x+y)+c2*x*y
        am=sum(a[i]*a[m-i]*b[i] for i in range(1,m))
        need(am>0)
        rem=(a[m]*(em*b[m]-1)-sum(a[i]*a[m-i]*dm(b[i],b[m-i]) for i in range(1,m)))/am
        return Qm,em,dm,rem
    table={j:coeff(j) for j in range(4,N+1)}
    options=[(j,b[j]) for j in range(1,5)]+[(5,L),(5,U)]
    def lifted(i,j,k):
        ext=options[k][0]
        u,x=options[i]
        v,y=options[j]
        W=(x+y)/2
        if u<=4 and v<=4:
            choices=[u+v]
        else:
            choices=range(max(u+v,N+1-ext if ext<=4 else 0),N+1)
        vals=[]
        for h in choices:
            if h<=3:
                vals.append((h,a[h]/a2[h],a[h]*b[h]/a2[h]))
            else:
                qm,em,dm,rem=table[h]
                gm=dm(x,y)+rem*W
                vals.append((h,(em*W+gm)/(qm*em-1),(W+qm*gm)/(qm*em-1)))
        if u>4 or v>4:
            for e in (e3.lower(),e3.upper()):
                G=d([x,y])+e*W
                vals.append((17,(eta*W+G)/(q*eta-1),(W+q*G)/(q*eta-1)))
        return vals
    pairs={(i,j,k):lifted(i,j,k) for i in range(len(options)) for j in range(len(options)) for k in range(len(options))}
    aa=d([0,0])
    ab=d([1,0])-aa
    bb=d([1,1])-2*ab-aa
    out=[]
    # r2,r3,r4, then six theta and six nu, in thousandths
    weights=[
        [900,1018,795,0,14,0,0,0,0,1030,0,0,0,0,0],
        [898,899,788,1047,0,440,0,0,458,0,196,0,220,0,0],
        [0,1135,0,0,0,90,0,0,78,0,0,0,0,0,0],
        [1247,787,1035,0,0,0,0,0,0,0,0,0,0,0,0],
        [471,1122,1004,0,0,0,288,268,123,0,0,0,0,0,0]
    ]
    need(all(len(v)==15 and min(v)>=0 for v in weights))
    for row,(B,sgn) in enumerate([(L,1),(U,-1),(emin,1),(emax,-1),(M,1)]):
        r,th,nu=weights[row][:3],weights[row][3:9],weights[row][9:]
        if row<2:
            f=q-B
            c0=f*aa
            c1=f*ab+(1-B*eta)/2
            c2=f*bb
        elif row==4:
            f=D(1)
            c0=aa-(q*eta-1)/M
            c1=ab+eta/2
            c2=bb
        else:
            f=D(1)
            c0=c2=D(0)
            c1=-B/2
        def term(i,j,k):
            idx,y=options[k]
            def bound(m,h,t):
                w=2000 if idx==1 else r[idx-2] if idx<=4 else 2000-r[m-2] if m<=4 else 1000
                v=sgn*w*(h*(c0+c1*y)+t*(c1+c2*y))
                if m>=17:
                    v+=th[k]*(L*h-t)+nu[k]*(t-U*h)
                return (v/1000).lower()
            return min(bound(*a) for a in pairs[i,j,k])
        vals=[]
        for i,j,k1 in combinations_with_replacement(range(len(options)),3):
            if k1<4:  # three indices <=4 cannot sum to n>=17
                continue
            dd=d([options[i][1],options[j][1],options[k1][1]])
            val=(term(i,j,k1)+term(i,k1,j)+term(j,k1,i))/3+sgn*f*(dd+e4)
            vals.append(val.lower())
        out.append(min(vals))
    return out


if __name__=='__main__':
    rows=[certify(p,p+2,1000) for p in range(1164,1300,2)]
    need(len(rows)==68 and all(len(v)==5 for v in rows))
    minima=[min(col) for col in zip(*rows)]
    need(min(minima)>D(8)/10000)
    print("PASS 68 closed cells from 291/250 to 13/10")
    for name,val in zip(('L','U','Emin','Emax','D'),minima):
        print("PASS",name,"minimum signed bound",val)
