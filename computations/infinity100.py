'''Rigorous high-frequency bounds for the transformed profile in both characters.
Run beside profiles99.py and drift99.py with Python 3.12 and python-flint 0.9.0.
Mathematical constants and existence argument are in Infinity100.md.
'''
from pathlib import Path
source=Path("profiles99.py").read_text().split('f,g=solve(210)')[0]
exec(source)
N=60
m=420
f,g=solve(N)
build(N,m)
ctx.cap=m
A0=[(x+y)/2 for x,y in zip(M[0],M[1])]
z=P([0,1])
X0=flow(z,m+1)
ctx.cap=m

def mul(A,B):
    a,b,c,d=A;e,f,g,h=B
    return [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]
def det(A):return A[0]*A[3]-A[1]*A[2]
def adj(A):return [A[3],-A[1],-A[2],A[0]]
def norm(A,w,i=0):
    return sum(abs(A[k])*w**(k-i) for k in range(i,m))

AA=[2+chi-t,-1-h,(L-L2)/a**2,(N1-N2)/a**2]
BB=[2-chi+t,1+h,-r*L/a**2,-r*N1/a**2]
# The two columns are kernels of M(-1) and M(-1/r).
diff=(2*(1-1/r)+chi*(1+1/r))/(1+1/r)
P0=[A,B(1),B(1),diff]
AP0=mul(A0,P0)
QP=mul(adj(AP0),mul([-z1[1]-z2[1] for z1,z2 in zip(BB,AA)],P0))
Z=mul(adj(AP0),mul([-z1[1]-r*z2[1] for z1,z2 in zip(BB,AA)],P0))
S0=[QP[0]/det(AP0)/2,Z[1]/det(AP0)/(1+r),B(0),B(0)]
P1=mul(P0,S0)
PP=[x+y*z for x,y in zip(P0,P1)]
AP=mul(AA,PP)
BP=[q(X0) for q in mul(BB,PP)]
H=mul(adj(AP),BP)
H0=det(AP)
R=H[0]-H0
w=B(1)/5
need(B('1.88')<rho<2 and B('.95')<a<1 and 0<r<B('.03'))
need(all(q.prec>=m for q in [h,t,R0,R1,X0,*AP,*BP,*H,H0,R]))
for q in (h,t):
    need(norm(q,B('.27'))<B('.6'))
for j in (0,1):
    need(sum(norm(q,B('.27')) for q in PP[2*j:2*j+2])<3)
print('PASS transformed degree 60 input and frame norms')
# Cauchy outside the series truncation, including determinants and products.
tail=10**16*(4*w)**m/(1-4*w)
need(tail<B('2e-24'))
need(abs(H0[0])-w*norm(H0,w,1)-tail>4)
need(all(norm(q,w)+tail<5 for q in AP))
need(all(q[j].contains(0) for q in (R,H[1]) for j in range(2)))
need(norm(R,w,2)+norm(H[1],w,2)+2*tail/w**2<19)
need(norm(H[2],w)+norm(H[3],w)+2*tail<1)
print('PASS inverse norm below 5/2 and scaled first row excess below 5')
need(all(q[j].contains(0) for q in (R0,R1) for j in range(1,N+1)))
defect=10**5*(4*w)**m/(1-4*w)
need(all(norm(q,w,N+1)*w**(N+1)+defect<B('4e-25') for q in (R0,R1)))
print('PASS defect below 4e-25 times (5 abs(xi))^61')
need(5*B('2.1')<11 and 5*(1+B(20)/36)<9)
need(B('2.5')*B('4e-25')*B('52.5')*(B('52.5')/36)**20<B('1e-17'))
need(B('2.5')*2*10**5*24**2*3<B(10)**9)
need(10**9*B('1e-17')*36<1)
print('PASS invariance and polynomial decay inequalities')
# Single vertical ray, for each character. The parity bounds then follow by averaging.
Y=B(26)
rr=1/(1-2/Y)
ss=2*rr**3/Y
need(rr**2+ss<2)
q=4/Y.sqrt()
need(J.prec>=m and q<1)
tail=10**5/Y*q**m*(m/(1-q)+q/(1-q)**2)
need(tail<B('1e-30'))
err=B('3e-11')*2/(B('.03')**2*Y)
need(err<B('3e-9') and 10**5*B('24e-17')/(1-B('24e-17'))<B('3e-11'))
def d2_integral(z):
    return sum(abs(z[j])*(B(j)/2)*((B(j)/2+1)*rr**2+ss)*Y**(-1-B(j)/2)/(1+B(j)/2) for j in range(1,m))
for z,s in ((t,'.00785'),(h,'.01038'),(J,'.01833')):
    need(d2_integral(z)+tail+err<B(s))
print('PASS single-ray second derivative integrals from height 26, t < .00785, a < .01038, J < .01833')
