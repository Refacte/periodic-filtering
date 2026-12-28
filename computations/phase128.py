"""Phase shift guard and sharp limitations of the unrefined observations.
Default is a small arithmetic and observer test using synthetic terminal rows.
Passing an integer node runs an expensive full residual127 calculation with
the observer in the very same process. Only the latter can give path evidence.
Use the package root and keep assertions enabled.
"""
from pathlib import Path
from math import factorial
import csv,sys
sys.path.insert(0,str(Path.cwd()))
from flint import arb as B,acb as C,ctx
if not __debug__:raise RuntimeError
def constants():
    ctx.dps=120
    rho=B('6381510e-12')
    J,M=2450,21000
    h=rho/(1-rho); t=(M+32)*h
    eps=t.expm1()/t-1
    assert t<B('.135') and eps<B('.071')
    assert (M-32)*(1-eps)>19400 and (M+32)*(1+eps)<22600
    W=B('.00724')
    assert 1/(W*B(22600).sqrt())>B('.91')
    assert 1/(W*B(19400).sqrt())<B('.993')
    assert (1+h*22600)/(2*(19400-2))<B('3.1e-5')
    cap=1/(W*B('.90'))**2
    assert cap<23600
    assert 2*(cap+2)/(B('.90')*(1-h*cap))<64000
    assert B('.131')/(1-rho/B('.003'))*(W/B('.026'))<B('.04')
    assert 1/(1-rho)/2<B('.501')
    def e(r,p,t):return B('2.39e10')*r+4*B('1e-1171')+B('.501')*p+B('1.15e7')*t
    assert e(B('1e-1171'),B('6.4e-1159'),B('1e-1173'))<B('3.24e-1159')
    assert B('3.24e-1159')*B('5.227e1159')+B('.001')<17
    assert e(B('1.68e-1173'),B('6.4e-1165'),B('1e-1173'))<B('4.05e-1163')
    assert e(B('1.68e-1173'),B('5e-1165'),B('1e-1173'))<B('4.05e-1163')
    print('PASS position shift thresholds for 260 and 261')
    for k,s,goal in [(256,'3e-1146',43),(260,'5e-1161',1500)]:
        c=B(s)
        a=(2*B.pi()**2)**k/(factorial(k-3)*226*227*B('4503063780.4878928094','1e-8'))
        w=B('1.102')/4096
        assert c*(w/rho)**k*(1+w/B('.00015'))**4<B('1e-715')
        cost=c*(1+rho/B('.00015'))**4
        assert cost<B('1.2')*c and B('.04')*B('3.1e-5')*cost<B('5e-1152')
        if k==260:assert cost<B('1e-1160')
        shift=a*c/(2*rho**k)
        assert shift>goal
        print('PASS phase ambiguity at order',k+1,'displacement',shift.str(8))
def observe(start,log):
    # Read live locals on return from each of the two actual Horner evaluations.
    # No re-execution or call to elementary functions is made by the profiler.
    def checked(j,y,par,A,T,proof):
        if not proof:return start(j,y,par,A,T,proof)
        samples=[]
        def trace(frame,event,result):
            if event=='return' and frame.f_code.co_name=='val' and frame.f_globals is start.__globals__:
                samples.append(frame.f_locals['x'])
        assert sys.getprofile() is None
        sys.setprofile(trace)
        try:out=start(j,y,par,A,T,proof)
        finally:sys.setprofile(None)
        assert len(samples)==2
        log.append((j,y,par,A,T,samples,out[0]))
        return out
    return checked
def read(data):
    j,y,par,A,T,samples,state=data
    z,a,sig,h=par
    assert len(A)==len(T)==2002
    ctx.dps=1400
    q=samples[0].mid()
    assert q==samples[1].mid() and q.is_exact()
    assert q.real>0 and abs(q)<1 and abs(y)<B('2.5')
    U=1/(B('.00724')*q)**2
    assert U.real>19000 and abs(h*U)<B('.16')
    v=(1+h*U).log()/h
    assert abs(v-21000)<31 and abs(sig)<2
    diff=abs(v-21000-y-sig*(U.log()-h*v))
    assert diff<B('5e-1165')
    # Direct, separate powers prevent growth of an interval Horner error.
    powers=[q**r for r in range(2002)]
    errs=[abs(sum(t*b for t,b in zip(row,powers))-w) for row,w in zip((A,T),state)]
    assert max(errs)<B('1e-1173')
    return j,diff.str(10),max(errs).str(10)
def test_observer():
    import grid121,station121,inspect
    src=inspect.getsource(station121.start)
    grid=inspect.getsource(grid121.setup)
    for a,b in [('L,d,w=settings(j)',"L,d,w=2001,0,'.00724'"),
                ('if j==224','if j!=0'),('1e-903','1e-1160'),('2e-903','2e-1160'),('1e-880','1e-1150')]:
        assert a in grid and b in grid and src.count(a)==1
        src=src.replace(a,b)
    ns=dict(vars(station121))
    exec(src,ns)
    pos=list(csv.reader(Path('positions124.csv').read_text().splitlines()))[1:]
    model=grid121.model()
    for i in [0,53,107,214]:
        ctx.dps=3580
        z=grid121.mesh(i)
        a,b,h=grid121.solve(z,model,3540)
        par=[z,a,(2*b-1)/h,h]
        j,n,x,m,t=map(int,pos[i])
        assert j==i
        y=C(B(n)*B(2)**x,B(m)*B(2)**t)
        if not i:
            y=y.real
            par=[b.real for b in par]
        # Synthetic polynomial. The observer check is independent of path success.
        ctx.dps=1400
        v=B('.21') if i==0 else C(B('.21'),B('.08'))
        A=[v**j/16 for j in range(2002)]
        T=[v**j/32 for j in range(2002)]
        ctx.dps=1180
        log=[]
        observe(ns['start'],log)(i,y,par,A,T,True)
        assert len(log)==1
        print('PASS synthetic rows only',*read(log[0]))
def one_node():
    import fast122
    setup=fast122.setup
    log=[]
    def wrapped(i,dat):
        flow,data=setup(i,dat)
        ns=flow.__globals__
        ns['start']=observe(ns['start'],log)
        return flow,data
    fast122.setup=wrapped
    try:exec(compile(Path('residual127.py').read_text(),'residual127.py','exec'),dict(__name__='__main__'))
    finally:fast122.setup=setup
    assert len(log)==1
    print('PASS same-run phase and terminal coordinates',*read(log[0]))
if __name__=='__main__':
    if len(sys.argv)==1:
        constants()
        test_observer()
    elif len(sys.argv)==2:
        assert 0<=int(sys.argv[1])<215
        one_node()
    else:raise ValueError('optional node only')
