from phaseguard import arb,arb_mat,ctx,Q,ball,setup,forward,back,right,Z,C,P,U,comb,factorial
if not __debug__:raise RuntimeError('enable assertions')
def outer(n=272,k=96):
 setup(k,1100)
 cos=[(arb.pi()*j/(2*n)).cos() for j in range(4*n)]
 neg=Z(forward(6))
 rows=[]
 for i in range(n):
    r=arb(31)/20+3*cos[2*i+1]/4
    f=Z(back(right(r),8))-neg
    assert f.prec>=k+1
    rows.append([f[j] for j in range(4,k+1)])
 ctx.prec=180
 mat=arb_mat([[(1 if j==0 else 2)*cos[((2*i+1)*j)%(4*n)] for i in range(n)] for j in range(n)])
 d=mat*arb_mat(rows)
 rho=arb(6)/5
 R=arb(4)/25
 u=arb(1)/10
 M=10**8
 h=u/R
 extra=M/u**4*h**(k+1)/(1-h)
 cheb=4*M*rho**(1-n)/(rho-1)/R**4/(1-h)
 assert extra<ball(Q('4.3e-8')) and cheb<ball(Q('3e-9'))
 print('tail',extra.str(7),cheb.str(7))
 def terms(j):return sum(abs(d[i,j-4]) for i in range(1,n))/n
 z=d[0,0]/n+arb(0,terms(4)+cheb)
 print('quartic',z.str(18))
 b=sum((terms(j)+abs(d[0,j-4])/n)*u**(j-4) for j in range(5,k+1))+extra+cheb
 print('higher',b.str(10))
 T=arb(0)
 interval=arb(0).union(u)
 for j in range(k,3,-1):
    T=T*interval+d[0,j-4]/n+arb(0,terms(j))
    if j<=6:print(j,T.str(12),d[0,j-4]/n)
 T+=arb(0,extra+cheb)
 print('total',T.lower().str(12),T.upper().str(12))
 assert ball(Q('.04534'))<T<ball(Q('.04957'))
def central():
 m=20
 top=64
 d=Q(253,1000)
 v=Q(1,10)
 # Absolute error in each sum beyond total weight 64.
 cut=Q(1,10**12)
 assert 12*65**4*(1/d)**10*(d*Q(4,3))**65 < cut
 assert 12*3**10*Q(4,9)**65 < cut
 D={(j,k):cut for j in range(4) for k in range(5-j)}
 a=b=cut
 for j in range(0,top//2+1):
  for i in range(0,top-2*j+1):
   u=abs(U(i,j,m))
   if not u:continue
   assert i+2*j>=m+2
   if j<=3:
    for k in range(5-j):D[j,k]+=u*comb(i,k)*factorial(k)*d**(i+2*j-10)
   elif i>=2:a+=u*d**(i-2)*v**(j-4)
   else:b+=u*d**i*v**(j-5)
 f=Q(13,10);g=2*f**3;h=12*f**5;z=120*f**7
 r2=D[2,0]+f*D[1,1]+(g*D[0,1]+f*f*D[0,2])/2
 r3=D[3,0]+f*D[2,1]+(g*D[1,1]+f*f*D[1,2])/2+(f**3*D[0,3]+3*f*g*D[0,2]+h*D[0,1])/6
 r4=(f*D[3,1]+(g*D[2,1]+f**2*D[2,2])/2
     +(h*D[1,1]+3*f*g*D[1,2]+f**3*D[1,3])/6
     +(z*D[0,1]+(4*f*h+3*g*g)*D[0,2]+6*f*f*g*D[0,3]+f**4*D[0,4])/24)
 rc=81*D[0,0]+27*(D[1,0]+f*D[0,1])+9*r2+3*r3
 print('m',m,'a,b,r2,r3,r4,rc',*[float(x) for x in (a,b,r2,r3,r4,rc)])
 # Gain twelve powers in the low layers, retaining the first reverse site.
 p=Q(201,1000)
 e=Q(228,1000)
 assert e+e*e/2>=d and (Q(5,8)+Q(9,2))*d<=f and 2+d<=2*f
 S=2*p*(p/d)**12+d*d+2*d*(e/d)**12
 total=a+2*b+max(r4,rc)*S
 print("weighted tails and central error",float(S),float(total))
 assert S<Q(235,1000) and total<Q(15,100000)
 assert -Q(1,100)<C(4)<0 and 0<C(7)<Q(1,200)
 assert sum(abs(P(i,j))*3**i*Q(4,25)**j for i in range(1,m+1) for j in range((m-i)//2+1))<2*10**7
 assert C(3)==Q(863,60480) and 0<C(5)<Q(1,100)

if __name__=='__main__':
 central()
 outer()
 print("PASS fourth-order signed enclosure, 272 nodes and 96 degrees")

