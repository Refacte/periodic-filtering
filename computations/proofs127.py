"""Write or independently cross-check the compact integer certificate inputs for Lean."""
from pathlib import Path
import io,contextlib,sys
from fractions import Fraction as F
with contextlib.redirect_stdout(io.StringIO()):
    from cone126 import B,vec
if not __debug__: raise RuntimeError
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def diff(a,b):return [x-y*dot(a,b)/dot(b,b) for x,y in zip(a,b)]
def box(w):
    a=w*10**9
    l=int(float(a.lower()))-3;h=int(float(a.upper()))+3
    assert l<a<h
    return l,h
def code(m,Q,k,prim,X):
    J,v=vec(m,k,Q,prim); d=J[-1]
    bs=[box(v0) for v0 in v]
    w=[F(X,1000)**r for r in J];u=diff([r*b for r,b in zip(J,w)],w)
    cs=diff(diff([F(-l-h,2*10**9) for l,h in bs],w),u)
    a=[0]*(d+1);b=[(0,0)]*(d+1)
    for j,y,z,h in zip(J,cs,w,bs):a[j]=round(y*z*10**14);b[j]=h
    q=[0]*(d+1)
    for j in range(d,1,-1):q[j-2]=a[j]+2*q[j-1]-q[j]
    a[1]=q[1]-2*q[0];a[0]=q[0]
    assert min(q[:-2])>0 and a[-1]>0
    rows=[(a[j]*X**(d-j)*1000**j,q[j]*X**max(0,d-2-j)*1000**j,*b[j]) for j in range(d+1)]
    worst=sum(max(c*l,c*h) for c,t,l,h in rows)
    assert worst<0 and worst**2*100000**2>sum(c*c for c,*_ in rows)*(100008*10**9)**2
    assert all(c==0 for c,*_ in rows[11:-1])
    return '['+',\n'.join(str(r) for r in rows)+']'
for p,k,Q,X,last in [(0,0,'42.55',1091,325),(0,4,'1165',1063,316),
                     (1,0,'42.09',1082,325),(1,4,'882.6',1056,316)]:
    f='Proof'+str(X)+'v127';lines=['import Cert127','namespace Filter127.Cert','set_option maxRecDepth 16000','set_option maxHeartbeats 0']
    for m in range(249,last+1):
        lines+=['def b%d_%d : List Row := '%(X,m)+code(m,Q,k,p,X)]
    for i in range(249,last+1,10):
        blocks=', '.join('b%d_%d'%(X,j) for j in range(i,min(i+10,last+1)))
        name='batch%d_%d'%(X,i)
        lines+=['theorem '+name+' : ['+blocks+'].all (check '+str(X)+') = true := by decide +kernel','#print axioms '+name]
    lines+=['end Filter127.Cert']
    raw=('\n'.join(lines)+'\n').encode()
    path=Path('../lean')/(f+'.lean')
    if sys.argv[1:]==['--write']:path.write_bytes(raw)
    assert path.read_bytes()==raw
    print('PASS',f,last-248,'rational certificates')
