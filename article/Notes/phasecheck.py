"""Additional perturbation and asymptotic diagnostics for Theorems 20-22."""
from Binary import binary,d,Q,D,getcontext
if not __debug__:raise RuntimeError("enable assertions")

def solve(matrix):
    for j,row in enumerate(matrix):
        pivot=row[j]
        for i in range(len(row)):row[i]/=pivot
        for r in matrix:
            if r is row:continue
            c=r[j]
            for i in range(len(r)):r[i]-=c*row[i]
    return [r[-1] for r in matrix]

def run():
    getcontext().prec=47
    pi=D("3.1415926535897932384626433832795028841971693993751")
    for p in [Q(1,10),Q(1,4),Q(2,5),Q(1,2)]:
        # Only the rational risks are certificates. The six-point interpolation
        # with series evaluation of atan is a check on the predicted phase.
        rows=[]
        for n in (64,128,256,512,1024,2048):
            a,b=binary(n,p,144)
            x=(d(p*(1-p)-(a+b)/2)).sqrt()/d(2*p*(1-p))
            assert 0<x<D('.05')
            phi=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(21))
            rows.append([x**i for i in (0,2,3,4,5,6)]+[pi/phi-n])
        g,b,c,*_=solve(rows)
        pred=pi*d(1-2*p)**2/3
        print(p,'shift, quadratic, cubic, predicted cubic',*[round(t,10) for t in (g,b,c,pred)])
        assert abs(c-pred)<D('.000002')
        if p==Q(1,2):assert abs(b+D('.37784594841647'))<D('.0000002')
    for p in (Q(1,2000),Q(1,64),Q(13,97),Q(4,9)):
        for n in (2,3,4,5,9,20,31,32,33,63,64,65):
            a,b=binary(n,p,184)
            l,h=binary(n,1-p,184)
            assert a<=h and l<=b
            if n==2:assert a==b==0
            if n==3:
                v=d(p)*(1-d(p))/(d(p).sqrt()+(1-d(p)).sqrt())**2
                assert d(a)-D('1e-44')<v<d(b)+D('1e-44')
    print('PASS 120 additional rational minimax enclosures and phase diagnostics')
if __name__=='__main__':run()
