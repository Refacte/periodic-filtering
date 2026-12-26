'''Validated finite deformation of the degree-60 input polynomials.
Run with Python 3.12 and python-flint 0.9.0 from the package root.
'''
from pathlib import Path
from flint import arb_mat as Matrix
# Reuse the continuum jet and differentiated equations.
exec(Path("infinity100.py").read_text().split("print('PASS transformed")[0])
ctx.cap=68
I=P([1])
q=z*z
D0=I
for it in range(65):D0=1+rho*(1+q*D0).log()
d0=1+q*D0
den=1-rho*q/d0
dr=q*d0.log()/den
dh=D0+q*(D0**2/2-rho*D0+rho*D0/d0)/den
need(all((X0**2*d0-q)[i].contains(0) for i in range(63)))
xcol=[-X0*dr/(2*d0),-X0*dh/(2*d0)]
Bs=[p(X0) for p in BB]
vel=[p.derivative()(X0) for p in (h,t)]
rows=[(i,j) for j in range(1,61) for i in range(2) if (i,j)!=(1,1)]
cols=[(i,j) for j in range(1,61) for i in range(2) if (i,j) not in [(1,3),(1,59)]]
def vec(Q):
    need(all(p.prec>=61 for p in Q))
    return [Q[i][j]*4**(-j) for i,j in rows]
def move(x):
    return vec([(Bs[2*i]*vel[0]+Bs[2*i+1]*vel[1])*x for i in range(2)])
need(t[1]>1 and rho<B("1.89") and sum(map(abs,S0))<B(".49"))
need(all(sum(norm(q,B(".27")) for q in PP[2*j:2*j+2])<B("2.53") for j in (0,1)))
xp=[I]
for j in range(60):xp.append(xp[-1]*X0)
def col(i,j):
    return vec([(AA[2*k+i]*z**j+Bs[2*k+i]*xp[j])*4**j for k in range(2)])
M0=Matrix([col(*c) for c in cols]+[move(xcol[0])]).transpose()
mi=M0.inv()
def colsum(m):
    return max(sum(abs(m[i,j]) for i in range(m.nrows())).upper() for j in range(m.ncols()))
# Direct rate derivative at fixed input and substitution.
chp=1-chi**2
ep=(a*(t+1+h)).exp();em=(a*(t-1-h)).exp()
pa=ep*(t+1+h);ma=em*(t-1-h)
Ua=(pa+ma)/2+(2+chi-t)*(pa-ma)/(2*(1+h))+chp*V/4
Va=2*(pa-ma)/(1+h)
ca=vec([chp*(h-h(X0)),(Ua-Va-r*(Ua(X0)-4*U(X0)))/a**2])
rates=Matrix([ca,move(xcol[1])]).transpose()
need(colsum(mi)<863 and colsum(mi*rates)<B('1.55'))
print('PASS inverse, data, response upper bounds',colsum(mi).str(7),colsum(rates).str(7),colsum(mi*rates).str(7))
print('negative rho derivatives',[(mi*rates)[118,j].str(7) for j in range(2)])

ctx.cap=420
I=P([1])
# Recompute dr and dh, derivatives through the high order used for tails
q=z*z
D0=I
for it in range(220):D0=1+rho*(1+q*D0).log()
d0=1+q*D0
den=1-rho*q/d0
dr=q*d0.log()/den
dh=D0+q*(D0**2/2-rho*D0+rho*D0/d0)/den
Bs=[p(X0) for p in BB]
vel=[p.derivative()(X0) for p in (h,t)]
ep=(a*(t+1+h)).exp();em=(a*(t-1-h)).exp()
pa=ep*(t+1+h);ma=em*(t-1-h)
Ua=(pa+ma)/2+(2+chi-t)*(pa-ma)/(2*(1+h))+chp*V/4
Va=2*(pa-ma)/(1+h)
dercol=[chp*(h-h(X0)),(Ua-Va-r*(Ua(X0)-4*U(X0)))/a**2-2*R1/a]
for j in range(2):
 sol=-mi*rates
 z0=[[B(0)]*61 for i in range(2)]
 for k,(i,n) in enumerate(cols):
    z0[i][n]=sol[k,j]*4**n
 u,v=map(P,z0)
 xp=-X0*(dr*sol[118,j]+j*dh)/(2*d0)
 up=u(X0)+vel[0]*xp;vp=v(X0)+vel[1]*xp
 for i in range(2):
    y=AA[2*i]*u+AA[2*i+1]*v+Bs[2*i]*up+Bs[2*i+1]*vp+(1-j)*dercol[i]
    need(y.prec>=418 and sum(abs(y[k])*w**k for k in range(61,418))<B('6e-23'))
    print('PASS variation',i,j,y.prec,sum(abs(y[k])*w**k for k in range(61,418)).str(5))
    need(all(y[n].contains(0) for n in range(1+i,61)))
R=B('.0005')
ratio=B('.8')
need(500*3/R*ratio**418/(1-ratio)<B('1e-32'))
need(119*500*2/R**2*863*15**2<B('1e17'))
need(119*500*10/R**2*863*15*B('1e-20')<B('.01'))
need((500/R*B('1e17')+1000*15**2/R**2)*B('1e-40')*ratio**61/(1-ratio)<B('6.2e-23'))
need(3*B('6.3e-6')*B('52.5')*(B('52.5')/36)**18<B('.89'))
print('PASS Cauchy tails, finite correction and weighted defect bounds')
