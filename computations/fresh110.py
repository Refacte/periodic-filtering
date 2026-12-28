"""Stand-alone reconstruction of the critical Fourier observable, Theorem 126.
Dependencies: python-flint 0.9.0. No external files or imports from prior editions.
The audit gives the analytic arguments and explains the few inherited hypotheses.
"""
from flint import arb as R, acb as Z, arb_series as S, ctx

def check(test):
    if not test:
        raise ArithmeticError("interval test failed")

ctx.prec=1980
# Concavity selects a unique positive root. Enclose by direct sign bracket.
a=R('0.9575')
for j in range(9):
    v=(2*a).tanh()
    a=(a-(v-a)/(1-2*v*v)).mid()
left=a-R('1e-560')
right=a+R('1e-560')
check((2*left).tanh()>left and (2*right).tanh()<right)
a=left.union(right)
check(R('.95')<a<1)
chi=a.tanh()
r=(-4*a).exp()
fast=chi-2*a
check(R('0.01')<r<R('.03') and abs(fast)<2)

def row(A,T,d):
    # d=-1 current, d=1 delayed. Evaluate via endpoint exponentials.
    w=A+1
    u=(chi+2*d-T)/w
    E=(a*(T+w)).exp()
    F=(a*(T-w)).exp()
    g=(1+u)*E/2+(1-u)*F/2
    Q=(E-F)/(2*w)
    mult=(1 if d==-1 else -r)/(a*a)
    P=2-d*chi+d*T
    return (A*P+d*T,mult*g), (P,d*w), (
        mult*(a*((1+u)*E-(1-u)*F)/2-u*Q),mult*(a*g-Q))

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def det(M):
    (u,v),(s,t)=M
    return u*t-v*s
def solve(M,rhs):
    (u,v),(s,t)=M
    c,d=rhs
    return ((t*c-v*d)/det(M),(u*d-s*c)/det(M))
def mobius(Q,x):
    return tuple(p*x[0]+q*x[1] for p,q in Q)

# Formal shift w = 1 + x^2 (1 + rho log w).
def transform(rho):
    x=S([0,1])
    w=1+x*x
    for k in range(10):
        w=w-(w-1-x*x*(1+rho*w.log()))/(1-rho*x*x/w)
    return -x*w.rsqrt()

c=row(R(0),R(0),-1)[1:]
b=row(R(0),R(0),1)[1:]
even=[add(u,v) for u,v in zip(c,b)]
odd=[sub(u,v) for u,v in zip(c,b)]
check(abs(det(even))>1 and abs(odd[0][0])>1 and det(odd).contains(0))
def project(pair):
    return odd[0][0]*pair[1]-odd[1][0]*pair[0]

def extend(A,T,trial,rho):
    n=len(T)
    ctx.cap=n+3
    X=transform(rho)
    def residual(A,T,k):
        f,g=S(A),S(T)
        u=row(f,g,-1)[0]
        v=row(f(X),g(X),1)[0]
        check(all(z.prec>k for z in u+v))
        return tuple(z[k] for z in add(u,v))
    base=residual(A,T,n)
    check(project(base).contains(0))
    AA=A+[-(base[0]+odd[0][1]*trial)/odd[0][0]]
    TT=T+[trial]
    da,dt=solve(even,tuple(-v for v in residual(AA,TT,n+1)))
    AA.append(da)
    TT.append(dt)
    return AA,TT,project(residual(AA,TT,n+2))

A,T=[R(0)],[R(0)]
def obs(u,v):
    return extend(A,T,R(u),R(v))[2]
# R_3(z) = g*z + h*z^3. Determine both coefficients from z=1,2.
r1,r2=obs(1,0),obs(2,0)
h=(r2-2*r1)/6
g=r1-h
check(abs(h)>0 and -g/h>0)
A,T,rem=extend(A,T,(-g/h).sqrt(),R(0))
check(rem.contains(0))
# R_5 is affine in rho in the gauge T_3=0.
r0,r1=obs(0,0),obs(0,1)
check(abs(r1-r0)>0)
rho=-r0/(r1-r0)
check(R('1.88094')<rho<R('1.88095'))
A,T,rem=extend(A,T,R(0),rho)
check(rem.contains(0))
# For each remaining odd n, obstructions at degree n+2 are affine in T_n.
for n in range(5,60,2):
    g=extend(A,T,R(0),rho)[2]
    h=extend(A,T,R(1),rho)[2]-g
    check(abs(h)>0)
    A,T,rem=extend(A,T,-g/h,rho)
    check(rem.contains(0))
check(len(A)==len(T)==61 and T[1]>0 and T[3]==0)
print('PASS independent critical chart through degree 60 using obstructions at 3, 5 and each odd degree through 61')
print('alpha, linear center, rho',*(u.str(17) for u in [a,T[1],rho]))


def major(v,r0,lo=0):
    return sum(abs(z)*r0**j for j,z in enumerate(v) if j>=lo)

for p in A,T:
    check(major(p,R('.27'))<R('.6'))
    check(major([i*z for i,z in enumerate(p)][1:],R('.21'))<5)

def verify_frame():
    ctx.prec=800
    ctx.cap=552
    f,g=S(A),S(T)
    X=transform(rho)
    C=row(f,g,-1)
    B=row(f(X),g(X),1)
    tangent=mobius(C[1:],(f.derivative(),g.derivative()))
    current=mobius(C[1:],(1,fast))
    delayed=mobius(B[1:],(1,fast))
    H=det((tangent,current))
    n1=det((delayed,current))
    n2=det((tangent,delayed))
    # At most 10^21 on radius 1/4, including determinants.
    tail=5*R(10)**21*R('.8')**550
    def bound(q,j=0):
        check(q.prec>=550)
        return major([q[k] for k in range(550)],R('.2'),j)+tail
    check(abs(H[0])-bound(H,1)>6)
    for v in tangent+current:
        check(bound(v)<7)
    check(bound(n1)<1 and bound(n2)<1)
    for v in add(C[0],B[0]):
        check(all(v[j].contains(0) for j in range(61)))
        check(bound(v,61)<R('4e-25'))
    print('PASS direct endpoint formulas, two determinants for fast column, tangent, and both residuals through degree 549')
verify_frame()
ctx.prec=450
check(2*(R(26).log()+R.pi())+R('.01')<13)
check((R('26.5')/26)**3<R('1.04')**2)
check(R('4e-25')*26**R(1.5)*(R(25)/26)**30*(108+104/R('27.5'))<R('1e-20'))
check(3*R(10)**7*3*((1-R('1e-11'))**(-4)-1)<R('.01'))
print('PASS coordinate, adjacent gain, tail and nonlinear budget')


def norm(x):
    return abs(x[0])+abs(x[1])
def cut(x):
    return x[0].mid(),x[1].mid()
def polynomial(p,t):
    out=p[-1]
    for z in reversed(p[:-1]):
        out=out*t+z
    return out

def chart(y,sign):
    u=y+rho*y.log()
    for k in range(6):
        u=(u-(u-y-rho*u.log())/(1-rho/u)).mid()
    check(u.imag<-26 and abs(u-y-rho*u.log())<R('1e-119'))
    bump=R(0,R('2e-119'))
    t=sign/(u+Z(bump,bump)).sqrt()
    return (polynomial(A,t),polynomial(T,t)),t

N=4712
H=R('35.5')
I=Z(0,1)
def certify(m):
    y=Z(R(m)/2,-H)
    orient=1 if N%2==0 else -1
    exact,_=chart(y+N,orient)
    z=cut(exact)
    check(norm(sub(exact,z))<R('1e-16'))
    check(norm(add(row(*z,-1)[0],row(*chart(y+N+1,-orient)[0],1)[0]))<R('1e-85'))
    for j in range(N-1,-N-1,-1):
        orient=-orient
        pred,t=chart(y+j,orient)
        D=row(*z,1)[0]
        z=cut(pred)
        for k in range(5):
            x,y1,y2=row(*z,-1)
            defect=add(x,D)
            if norm(defect)<R('1e-106'):
                break
            z=cut(sub(z,solve((y1,y2),defect)))
        else:
            raise ArithmeticError(('orbit',m,j))
        check(norm(sub(z,pred))<R('1e-16'))
    # The measured center alone generates the proposal. Both rows are tested.
    dT=[k*t0 for k,t0 in enumerate(T)][1:]
    for i in range(4):
        t=(t-(polynomial(T,t)-z[1])/polynomial(dT,t)).mid()
    U=1/(t*t)
    d=(U-rho*U.log()-(y-N)).mid()
    check(abs(d)<R('1e-45'))
    earlier=chart(y-N-1+d,-orient)[0]
    check(norm(add(row(*earlier,-1)[0],row(*z,1)[0]))<R('1e-85'))
    print('PASS shift',m,'/2 with',2*N,'interior residuals <1e-106 and two joins <1e-85')
    return d

d=[certify(m) for m in range(4)]
pi=R.pi()
proj=(d[0]+I*d[1]-d[2]-I*d[3])*(pi*H).exp()/4
J=R(N-2)
tail=R('5e-25')*(J/2)**R('1.5')*(50/J)**30*(1+J/R('27.5'))
G=2*tail+(N+2)**2*(2*R('1e-85')+2*N*R('1e-106'))
check(G<R('2e-76'))
err=10**5*(pi*H).exp()*G+R('2e-15')*((135-4*H)*pi).exp()/(1-(-4*(H-27)*pi).exp())
print('force, total error, midpoint',G.str(7),err.str(7),proj.str(23))
check(err<R('1e-21'))
c1=proj+Z(R(0,err),R(0,err))
print('first harmonic',c1.str(24))


def realchart(x,s):
    u=x
    for _ in range(8):
        u=(u-(u-x-rho*u.log())/(1-rho/u)).mid()
    check(u>26 and abs(u-x-rho*u.log())<R('1e-100'))
    t=s/(u+R(0,'1e-99')).sqrt()
    return tuple(polynomial(B,t) for B in (A,T))

def box(z,e):
    return tuple(t+R(0,e) for t in z)

def matrix_norm(L,B):
    col0=solve(L,(B[0][0],B[1][0]))
    col1=solve(L,(B[0][1],B[1][1]))
    return max((abs(x)+abs(y)).upper() for x,y in zip(col0,col1))

def delay(y,N=100):
    # Tail estimate (2) for real arguments x>=y+N with r=x.
    x=y+N
    check(x>26)
    step=R('4e-25')*(25/x)**30
    agenda=x**R('1.5')*step*(1+x/R('27.5'))
    check(agenda<R('1e-20'))
    # weighted sum <= 6 agenda. Bound the input displacement and fast correction.
    tder=1/(2*(x-R('.01')).sqrt()*(x-R('.01')-2))
    e=(6*agenda*(500*tder+2/x**R('1.5'))+R('1e-90')).upper()
    terminal=realchart(x,1)
    z=cut(terminal)
    check(norm(sub(terminal,z))<R('1e-90'))
    for j in range(N-1,0,-1):
        # Midpoint Newton for the current pair, from the reflected delayed center.
        D=row(*z,1)[0]
        w=tuple(-v for v in z)
        for _ in range(11):
            val,g,h=row(*w,-1)
            v=solve((g,h),add(val,D))
            if norm(v)<R('1e-90'):
                break
            w=cut(sub(w,v))
        cur=row(*w,-1)
        g,h=cur[1:]
        J=(g,h)
        val=norm(solve(J,add(cur[0],D)))
        input_norm=matrix_norm(J,row(*box(z,e),1)[1:])
        next_e=(R('1.001')*(val+input_norm*e)).upper()
        check(next_e<R('1e-5'))
        Jbox=row(*box(w,next_e),-1)[1:]
        check(matrix_norm(J,[sub(v,u) for v,u in zip(Jbox,J)])<R('.0009'))
        check(norm(w)<R('2') and abs(w[1])+next_e<R('1.36') and det(Jbox)<0)
        z,e=w,next_e
    check(e<R('1e-29'))
    return box(z,e)

def omega_sign(y,sign):
    z=delay(y)
    G,U=row(*z,1)[0]
    ref=R('0.8804826911391903795194048216479650217')
    def stationary(t):
        T0=S([t,1])
        W0=(2+chi-G)/(2+chi-T0)
        value=row(W0-1,T0,-1)[0][1]+U
        check(value.prec>=3)
        return value[0],value[1],2*value[2]
    ctx.cap=3
    val,der,_=stationary(ref)
    check(stationary(R('.88','.0021'))[2]>2)
    check(stationary(R('.878'))[1]<0 and stationary(R('.882'))[1]>0)
    check(abs(der)<R('1e-20'))
    check(sign*val>abs(der)**2)
check(a<R('.958') and chi>R('.74') and 6-(16+4*R('.62'))*a/3>0)
omega=R('1.821343053479276515829064037730827029239002918')
for sign in [-1,1]:
    omega_sign(omega+R('1e-26')*sign,-sign)

print('PASS independent real-axis negative-determinant continuation and stationary bracket radius 1e-26')
omega=omega+R(0,'1e-26')
C=-c1*(-I*pi*omega).exp()/2
K=-C.imag*(pi*pi).exp()/pi
print('phase coefficient C',C.str(24))
print('scaled -lambda',K.str(23))
check(R('-.03928')<C.imag<R('-.03927') and 241<K<242)
print('PASS sign and scale of the junction coefficient')
check(abs(c1.real-R('.1060943454443164712792'))<R('7e-23'))
check(abs(c1.imag-R('.0260907204060988287429'))<R('7e-23'))
check(abs(K-R('241.725963176696733517'))<R('1e-18'))
print('PASS both Fourier coordinates within 7e-23 and scaled magnitude within 1e-18')

