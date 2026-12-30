"""Independent sign, width and cutoff checks. Run with python-flint and assertions."""
from inverse import inverse,physical,_input,_jump,Q
from flint import ctx,arb
from Binary import binary
from random import Random
if not __debug__:raise RuntimeError('enable assertions')

def ball(v):
    return arb(v.numerator)/v.denominator

def check(R,N,b):
    l,u,e=inverse(R,N,b)
    assert 0<l<=u<=(1+Q(1,2**b))*l
    ctx.prec=480+3*(N+b+e.bit_length())
    # Verify the signs independently by enclosing (7), on the original scale.
    T=ball(R)/2**N
    for x,side in [(l,-1),(u,1)]:
        v=ball(x)*(arb(2)**e)
        y=(1+v)/2
        i=1
        while not y>arb(2)**(b+100):
            y=(1+v+y*y)/2
            i+=1
            assert i<=N+2*b+350
        lo=(y/2).log()
        hi=lo+(1+(1+v)/(y*y)).log()
        if side<0:assert hi<T*2**i,(R,N,b,e)
        else:assert lo>T*2**i,(R,N,b,e)

def blocks():
    rng=Random(153)
    for j in range(72):
        P=rng.randrange(20,68)
        H=1<<P
        k=rng.choice([3,5])
        s=rng.randrange(2,200)
        R=H//((4<<k)*s)
        X=rng.randint(-R,R)
        V=rng.randint(0,R*R//H)
        m=(R.bit_length()+k-1)//k
        a=_jump(X,V,P,s,m)-1
        # Independent finer interval iteration on [-1,infty).
        t=1<<64
        l=u=X*t
        for _ in range(s):
            l+=(l*l+V*H*t*t)//(2*H*t)
            u-=( -u*u-V*H*t*t)//(2*H*t)
        assert a*t<=l<=u<=(a+3)*t
    # An isolated jump with a 101-digit length. No massive exponentiation.
    s=10**100
    P=704
    X=0
    V=7
    R=1<<354
    assert s*(4<<15)*R<=(1<<P) and V*(1<<P)<=R*R
    m=(R.bit_length()+14)//15
    a=_jump(X,V,P,s,m)-1
    assert s*V//2-3<=a<=s*V
    for N in (300,400,500):
        stats=[0,0]
        l,u,e=inverse(1,N,10,'fast',stats)
        c,d,f=inverse(1,N,10,'plain')
        assert e==f==0 and max(l,c)<=min(u,d) and stats[1]>0
        print('forced blocks',N,stats,'inverse lower scaled by 10^12',int(l*10**12))

def physical_check():
    ctx.prec=640
    count=0
    for j in (2,3,4,5):
        a=4<<j
        t=((-arb(a)).exp()*2**(2*a+140)).floor().unique_fmpz()
        assert t is not None
        for i in [0,1]:
            p=Q(int(t)+i,2**(2*a+140))
            A=-ball(p).log()
            assert (A>a if i==0 else A<a)
            for n in [2,3,j+2,j+3,19]:
                b=a*2+10
                l,u,e,h=physical(p,n,b)
                assert 0<l<u and (ball(u/l)).log()<80*2*ball(p)+arb(2)**(-b)
                assert A>=4*2**h and (h==n-2 or A<=arb('8.01')*(2**h))
                lo,hi=binary(n,p,4*a+270)
                gap=p*(1-p)
                assert l*(1<<e)*p*p<=gap-hi<=gap-lo<=u*(1<<e)*p*p
                count+=1
            print('cutoff',a,'side',i,'used',h,'canonical',j-i)
    return count

def run():
    cases=[(R,N,b) for R in [Q(1),Q(5,3),Q(11,64)] for N in (0,1,7,32,107,321) for b in (1,24,96)]
    cases+=[(Q(2**90+j,2**90)*Q(33,2),0,17) for j in [-1,0,1]]
    cases+=[(Q(10**65,3),0,160),(Q(7,11),2,512)]
    for t in cases:check(*t)
    for b in (1,2,4,6):
        for j in (-1,0,1):
            Mj=(64<<b)+j
            x,y,e=inverse(Q(7,4),Mj,b)
            l,u,f=inverse(Q(7,4),Mj,b+12,'plain')
            assert e==f==0 and x<=l<=u<=y<=(1+Q(1,2**b))*x
    for N,b in ((10**8,4),(10**100,256)):
        stats=[0,0]
        l,u,e=inverse(1,N,b,stats=stats)
        assert stats==[0,0] and e==0 and 0<l<u<=l*(1+Q(1,2**b))
        print('phase',N,b,'width times 10^100 as integer',int((u/l-1)*10**100))
    blocks()
    n=physical_check()
    print('PASS',len(cases),'independent inverse brackets, 72 block intervals, one huge block, 12 phase boundary tests, 2 huge exponents, 3 paired inversions and',n,'physical risk comparisons')
if __name__=='__main__':run()
