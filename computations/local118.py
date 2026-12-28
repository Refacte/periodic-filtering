"""Banach norm bounds for the rate and state derivatives of the moving matrices."""
from flint import arb as B,ctx
from pathlib import Path
from prefix114 import mm,inv
def frame():
    ns={}
    exec(Path("infinity100.py").read_text().split("AP=mul")[0],ns)
    # Evaluate the determinant and cofactor bounds of Infinity100 on .024.
    src=Path("infinity100.py").read_text()
    exec(src[src.index("AP=mul"):src.index("print('PASS transformed")],ns)
    AP=ns['AP'];H0=ns['H0'];norm=ns['norm'];w=B('.024')
    tail=B('1e16')*(4*w)**420/(1-4*w)
    low=abs(H0[0])-w*norm(H0,w,1)-tail
    high=max((norm(q,w)+norm(t,w)+2*tail).upper() for q,t in ((AP[3],AP[1]),(AP[2],AP[0])))
    assert low>0 and high/low<B('1.1')
    print('PASS critical inverse',(high/low).str(6))
    return ns['a'],ns['P0'],ns['P1']
class Ball:
    # Unital Banach algebra element with real center and nonnegative remainder
    def __init__(self,x,e=0):self.x=B(x);self.e=B(e)
    def __neg__(self):return Ball(-self.x,self.e)
    def __add__(self,b):
        b=lift(b);return Ball(self.x+b.x,self.e+b.e)
    __radd__=__add__
    def __sub__(self,b):return self+-lift(b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        b=lift(b)
        return Ball(self.x*b.x,abs(self.x)*b.e+abs(b.x)*self.e+self.e*b.e)
    __rmul__=__mul__
    def inv(self):
        t=abs(self.x)
        assert t>self.e,(self.x,self.e)
        return Ball(1/self.x,self.e/(t*(t-self.e)))
    def __truediv__(self,b):return self*lift(b).inv()
    def __rtruediv__(self,b):return self.inv()*b
    def exp(self):return Ball(self.x.exp(),self.x.exp()*self.e.expm1())
    def size(self):return abs(self.x)+self.e
def lift(b):return b if isinstance(b,Ball) else Ball(b)
class Dual:
    def __init__(self,x,d=0):self.v=lift(x);self.d=lift(d)
    def __neg__(self):return Dual(-self.v,-self.d)
    def __add__(self,b):
        b=dual(b);return Dual(self.v+b.v,self.d+b.d)
    __radd__=__add__
    def __sub__(self,b):return self+-dual(b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        b=dual(b);return Dual(self.v*b.v,self.d*b.v+self.v*b.d)
    __rmul__=__mul__
    def inv(self):return Dual(self.v.inv(),-self.d*self.v.inv()*self.v.inv())
    def __truediv__(self,b):return self*dual(b).inv()
    def __rtruediv__(self,b):return self.inv()*b
    def exp(self):return Dual(self.v.exp(),self.v.exp()*self.d)
def dual(x):return x if isinstance(x,Dual) else Dual(x)
def magn(A):return max((A[0].size()+A[1].size()).upper(),(A[2].size()+A[3].size()).upper())
def test(data,s,delta):
    ac,P0,P1=data
    s=B(s);delta=B(delta)
    costs=[]
    for k in range(6):
        a=Dual(Ball(ac,'.00031'),int(k==0))
        c=1-2/(1+(2*a).exp());R=(-4*a).exp()
        def block(i,j):
            w=Dual(Ball(1,delta),int(k==j))
            T=Dual(Ball(0,delta),int(k==j+1))
            p=(a*(T+w)).exp();q=(a*(T-w)).exp()
            g=(p+q)/2;b=(p-q)/(2*w)
            v=c+i-T
            dw=a*w*b+v*(a*g-b)/w
            dt=a*(g+v*b)-b
            A=(v+4,-w,dw/(a*a),dt/(a*a)) if i<0 else (4-v,w,-R*dw/(a*a),-R*dt/(a*a))
            return mm(A,[Dual(Ball(0,s),int(i>0 and k==5))*y+x for x,y in zip(P0,P1)])
        Q=block(-2,1);V=block(2,3)
        costs.append((magn([x.d for x in Q]),magn([x.d for x in V])))
    return costs
def check():
    if not __debug__:raise RuntimeError
    from chain117 import unpack
    from transpose118 import inp
    costs=test(frame(),'.024','.054')
    for (l,h),(v,w) in zip(costs,[('20.9','1.9'),('12.2','0'),('10.3','0'),('0','2.2'),('0','2.4'),('0','1.4')]):
        assert l<=B(v) and h<=B(w)
    print('PASS all six partial derivative bounds on the Banach balls')
    data,rows=unpack(inp('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8'))
    J=2450;r=B(2)**-12
    assert J*r<B('.6') and J*r/(1-r)<B('.599')
    t=B('.611')/2
    assert B('.599')*B('1.02')<2*t
    assert 3+2*(B(J).log()-B('.98').log()+t-(2-t.sinh()/t).log())<B('.02')*J
    val=t.exp()/(2-t.sinh()/t)/B('.98')
    assert val<B('1.187')**2 and 2*val/J<B('.0012')
    assert (B('1.187')**2+B('.599'))*B('1.003')<B('2.02')
    assert (1+2*B('2.02')/(J-B('2.02')))/(1-2*r/(1-r))<B('1.0022')
    assert B('1.0022')*(B('1.0022')*r/(1-r)).exp()<B('1.003')
    assert 2/(1-B('2.02')/J)/(1-2*r/(1-r))*(B('1.0022')*r/(1-r)).exp()<B('2.01')
    assert B('2.01')*(B('1.187')**2+B('.599'))<B('4.1')
    s=B('1.187')/B(J).sqrt()
    assert s/(1-B('2.02')/J).sqrt()<B('.024')
    assert B('.5')/(1-B('2.02')/J)**B('1.5')<B('.51')
    den=1-B('4.1')/J
    assert (B('1.003')+4*B('1.187')**2/J)/(1-r)/den<B('1.02')
    assert 4*B('1.187')**2*B('2.02')/(1-B('2.02')/J)/den<12
    assert B('.51')*s*B('1.02')<B('.013') and B('.51')*s*12/J<B('.0001')
    print('PASS exponential time, adjacent shift and common argument')
    mesh=B('.007');cap=B('.207');outer=B('.040')
    tail=cap*(r/mesh)**63/(1-r/mesh)
    assert tail<B('1e-92')
    for row in rows:
        val=sum(sum(abs(v)*(r*65536)**k for k,v in enumerate(t.coeffs()) if k>0)*B('.024')**j for j,t in enumerate(row))
        assert val+tail<B('.02')*r
    assert (B('.024')/B('.23'))**61+cap/(1-r/mesh)*B('.6')**270<B('1e-40')/J
    assert B('.02')+B('2.23')*B('.013')<B('.052')
    assert B('2.23')*B('.0001')+B('1e-40')<B('.001')
    assert B('2.23')*B('.024')+B('.052')*r+B('.001')/J<B('.054')
    assert B('1.24')*r<B('.00031')
    assert B('20.9')*B('1.24')+B('22.5')*B('.052')<28
    assert B('1.9')*B('1.24')+B('4.6')*B('.052')+B('1.4')*B('.013')<3
    assert B('22.5')*B('.001')+B('.001')<B('.04')
    assert B('4.6')*B('.001')+B('1.4')*B('.0001')+B('.001')<B('.01')
    assert B('1.1')*(28*r+B('.04')/J)<B('.01')
    # Bound the framed transfer directly by 1+33/j.
    assert 5*B('1.187')**2+B('1.1')*(3*B('.6')+B('.01'))+B('1.1')*(28*B('.6')+B('.04'))*(1+B(33)/J)<33
    assert (1+B(33)/J)*(1+B(1)/J)**229 < (1-B(10)/J)*(1+B(1)/J)**320
    v=B('.038')
    assert v/(1-B('.01')).sqrt()<outer
    assert (v*v+r/(1-r))*B('1.03')<B('.01')
    W=B('1e9')*J*(s/v)**642
    mismatch=cap/(1-r/mesh)*(s/outer)**270
    print('PASS moving tube at J',W.str(6),'chart mismatch',mismatch.str(6))
    # Critical P(s) inverse by cofactors.
    alpha,p0,p1=frame()
    det=abs(p0[0]*p0[3]-p0[1]*p0[2])
    assert det>2 and all(abs(x)<2 for x in p0) and all(abs(x)<1 for x in p1)
    assert W+4*mismatch<B('1e-58')
    print('PASS moving-frame error below 1e-58, degree 229 and both radii')
if __name__=='__main__':check()
