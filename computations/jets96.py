'''Additional interval checks of the first 160 normalized height signs at
individual rational rates. python-flint 0.9.0. This is a finite test.'''
from flint import arb as D,ctx
def need(c):
 if not c:raise ArithmeticError
def jets(L,n):
 L=D(L);r=(-L).exp();s=(-L/2).exp()
 h=L/2
 B=((1-r*r)+4*s*(1-r)-h*s*(1+r))/(1-r+h*s)
 need(2*(1-r)-h*(1+r)>0)
 z=-2/(B+(B*B-4*r).sqrt())
 need(-1<z<0)
 u=1/(2+2*s);v=u+D('.5')
 X=[D(0),-L*L]
 U=[u];V=[v];E=[1-u+r*u];F=[1-v+r*v]
 zp=[z**i for i in range(n+1)]
 for n in range(1,n+1):
    def term(t,e):
        a=t[0]
        h=-L*sum(i*t[i]*e[n-i] for i in range(1,n))/n
        b=sum(t[i]*(r*zp[n-i]-1)*X[n-i] for i in range(1,n))
        k=1-r-L*e[0]
        return h,-(h+b)/k,-(1-a+r*a*zp[n])/k
    h,u0,u1=term(U,E);g,v0,v1=term(V,F)
    if n>1:
        c=sum(V[i]*V[n-i]-U[i]*U[n-i] for i in range(1,n))
        a=(1-z**n)*(2*(v*v0-u*u0)+c)+2*z**n*(v0-u0)
        b=(1-z**n)*2*(v*v1-u*u1)+2*z**n*(v1-u1)
        X.append(-a/b)
    U.append(u0+u1*X[n]);V.append(v0+v1*X[n])
    E.append(h-L*E[0]*U[n]);F.append(g-L*F[0]*V[n])
 need(all(a<0 for a in X[1:]))
 return True

if __name__=='__main__':
 ctx.prec=1900
 rates=['0.000001','0.0001','0.001','0.01','0.025']+[str(i//20)+'.'+str(i%20*5).zfill(2) for i in range(1,77)]+['3.81','3.82','3.829','3.83','3.83001','3.830015','3.830016']
 n=160
 for a in rates: jets(a,n)
 print('PASS',len(rates),'individual subcritical rational rates from',rates[0],'to',rates[-1])
 print('PASS',n*len(rates),'strict Taylor sign enclosures')
