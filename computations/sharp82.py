'''No LP. Enclose the slow-pole overlap certificate with rational polynomials.
The order is first lambda to zero, then k large. Cell coefficients use t in [0,1].
'''
from fractions import Fraction as F
from math import comb

def check(b):
    if not b: raise ArithmeticError('invalid witness')

def val(poly,x):
    s=F(0)
    for t in reversed(poly):s=s*x+t
    return s

def ramp(j,k):
    if j<0:return [F(0)]*6
    if j>=k:return [F(1)]+[F(0)]*5
    return [sum(F(a*comb(n,i)*j**(n-i),k**n)
                for a,n in ((10,3),(-15,4),(6,5)) if n>=i) for i in range(6)]

def test(k):
    p=[[v-w for v,w in zip(ramp(j,k),ramp(j-1,k))] for j in range(k+1)]
    check([sum(q) for q in zip(*p)]==[1,0,0,0,0,0])
    Q=[3*q[0]/32 for q in p]+[F(0)]
    check(sum(Q)==F(3,32) and Q[0]==Q[-1]==0)
    vel=[q[1]/(16*q[0]) if q[0] else F(0) for q in p]+[F(0)]
    mass=F();lower=F();upper=F();rest=F();S=[F(0)]*8
    for j,q in enumerate(p):
        check(val(q,1)*3/32==Q[j+1])
        K=[Q[j],F(0)]+[c/((i+1)*(i+2)) for i,c in enumerate(q)]
        K[1]=Q[j+1]-sum(K)
        S=[a+b for a,b in zip(S,K)]
        J=[F(0)]+[c/(i+1) for i,c in enumerate(K)]
        def cut(l,r):return sum(J)-2*(val(J,r)-val(J,l))
        u,v=vel[j:j+2]
        w=(1+u-v)/2
        l=F(1,2)-(u+v)/(4*w)-w/2
        r=l+w
        check(0<l<r<1 and u+1-2*w==v and u+F(1,2)-(1-l)**2+(1-r)**2==0)
        lower+=cut(l,r);rest+=cut(F(1,4),F(3,4))
        # Two rational brackets from strict convexity. Compute a signed test
        # and charge both unresolved strips using a derivative bound.
        m=F(1,2)
        check(min(K[0],val(K,1))>=0)
        derivative=[i*K[i] for i in range(1,len(K))]
        if K[1]>=0 or val(derivative,1)<=0:
            upper+=sum(J)
            mass+=sum(c/(i+1) for i,c in enumerate(q))
            continue
        if val(K,m)>=0:
            left,right=F(0),F(1)
            for _ in range(40):
                m=(left+right)/2
                if val(K,m)<0:break
                if val(derivative,m)>0:right=m
                else:left=m
            check(val(K,m)<0)
        def root(a,b):
            # Positive or zero at a and negative at b, either orientation.
            for _ in range(25):
                x=(a+b)/2
                if val(K,x)<0:b=x
                else:a=x
            return a
        L=sum(i*abs(c) for i,c in enumerate(K))
        upper+=cut(root(F(0),m),root(F(1),m))+4*L*F(1,2**50)
        mass+=sum(c/(i+1) for i,c in enumerate(q))
    check(mass==1 and rest==F(1,32) and lower<=upper)
    check(S==[F(3,32),-F(1,2),F(1,2)]+[F()]*5)
    a,b=(32*lower-1)*k*k,(32*upper-1)*k*k
    check(0<a<=b)
    lo=int(a*10**7);hi=int(b*10**7)+1
    fmt=lambda i:str(i//10**7)+'.'+str(i%10**7).zfill(7)
    print(k,fmt(lo),fmt(hi),flush=True)
    return a,b

if __name__=='__main__':
    print('k lower upper, scaled excess on the slow-pole limit')
    for k in [8,16,32,64,128,256,512,1024]:test(k)
    print('PASS direct exact bounds, switch states, partition, folded kernel and rest test')
