'''Independent numerical checks on the interior reference, sections 32-35 and 43.
No optimization. Decimal arithmetic without directed rounding is diagnostic.
The final determinant tests on rational samples use exact fractions.'''
from decimal import Decimal as R, getcontext
from fractions import Fraction as Q
getcontext().prec=48
a,t,u,q,nu=R(2)/5,R(1)/20,R(3)/20,R(63)/3200,R(26)/25
def experiment(B):
 h=R(1)/B
 def cell(j):
    x=(-h*j).exp()
    f=x/2+x*x
    mu=(x/2+2*x*x)/f
    z=h*7/240*max(0,mu-nu)
    U=-h*q*mu/3+9*t*z/2
    V=-h*q*mu/3-7*t*z/2
    slack=h*t*q*nu/3+t*U
    assert slack>=R('-1e-40') and abs(z*slack)<R('1e-40')
    L=q-q*a*h*mu/3-(65*U+63*V)/160
    M=q-2*q*a*h*mu/3+(63*U+65*V)/160
    return x,f*(L+t*z),f*M,-u+U,u+V,f*z
 def arc(x,T,v,w,left,right,Z):
    m=(T+v-w)/2
    c=T/2-T*(v+w)/(4*m)
    l,r=c-m/2,c+m/2
    assert 0<l<r<T and (not Z or t<l)
    assert abs(v*T+T*T/2-(T-l)**2+(T-r)**2)<R('1e-40')
    # True normalized density at distance y is f(h(j+phase+y)).
    def k0(y):
        e=(-h*y).exp()
        return (x*(e-1)/2+x*x*(e*e-1)/4)/(h*h)+Z*max(y-t,0)
    b=(right-left-k0(T))/T
    def K(y):return left+b*y+k0(y)
    def deriv(y):
        e=(-h*y).exp()
        return b-(x*e+x*x*e*e)/(2*h)+(Z if y>t else 0)
    def primitive(y):
        e=(-h*y).exp()
        return (left*y+b*y*y/2+Z*max(y-t,0)**2/2
          +(x*((1-e)/h-y)/2+x*x*((1-e*e)/(2*h)-y)/4)/(h*h))
    assert K(0)>0 and K(T)>0 and K(c)<0
    if Z:assert K(t)>0
    # Strict convexity supplies exactly two roots.
    worst=0
    loss=0
    for v0 in (l,r):
        y=v0
        for _ in range(6): y-=K(y)/deriv(y)
        assert 0<y<T and abs(y-v0)<m/4 and abs(K(y))<R('1e-31')
        worst=max(worst,abs(K(v0)))
        loss+=2*abs(primitive(y)-primitive(v0))
    return worst,loss,deriv(0),deriv(T)
 worst=total=0
 prev=None
 anchor=R(1)
 active=0
 for j in range(B,6*B):
    x,L,M,v,w,Z=cell(j)
    f=x/2+x*x
    _,Y,_,end,_,_=cell(j+1)
    p,d,i1,o1=arc(x,a,v,w,L,M,Z)
    r,e,i2,o2=arc(x*(-h*a).exp(),1-a,w,end,M,Y,0)
    if prev is not None:anchor=min(anchor,(prev-i1)/f)
    anchor=min(anchor,(o1-i2)/f)
    prev=o2
    worst=max(worst,max(p,r)/f)
    total+=d+e
    active+=int(Z>0)
 assert R('.4')<anchor and 2*B<active<3*B
 assert worst<h*h and 0<total<h**3
 return [B,active]+[format(v,'.9g') for v in (anchor,worst/h**2,total/h**3)]
def det(M):
 M=[row[:] for row in M];z=Q(1)
 for i in range(len(M)):
    k=next(j for j in range(i,len(M)) if M[j][i])
    if k!=i:M[i],M[k]=M[k],M[i];z=-z
    pivot=M[i][i];z*=pivot
    for j in range(i+1,len(M)):
        w=M[j][i]/pivot
        M[j]=[x-w*y for x,y in zip(M[j],M[i])]
 return z
def ranks():
 for d in range(2,13):
    # Rational exponential samples, threshold strictly between samples d and d+1.
    r=Q(3,8);x=Q(1,4)
    tilt=lambda x:(x/2+2*x*x)/(x/2+x*x)
    threshold=(tilt(x*r**d)+tilt(x*r**(d+1)))/2
    contact=lambda x:-Q(7,240)*max(0,x/2+2*x*x-threshold*(x/2+x*x))
    tail=lambda x:x**3/(Q(1,2)+x)
    def hankel(f,n):return [[f(x*r**(i+j)) for i in range(n)] for j in range(n)]
    assert det(hankel(contact,d+1))==(-1)**(d*(d+1)//2)*contact(x*r**d)**(d+1)!=0
    assert det(hankel(tail,d+3))!=0
if __name__=='__main__':
 print('B active min_anchor/f max_switch_residual/(f*h^2) sum_normalized_curvature_defect/h^3')
 for B in (16,32,64,128):print(*experiment(B))
 ranks()
 print('PASS reference diagnostics and 22 exact nonsingular rational Hankel samples')
