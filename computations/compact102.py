"""Replay all compact charts for the deformed transform.
Use only the regular rectangle and the independent delayed collar.
"""
from pathlib import Path
from flint import arb as B,acb as C,ctx
import contour100 as c
from contour100 import need
# The additive row change on parameter perturbation is included in every step.
src=Path("contour100.py").read_text()
sub=src[src.index('def solve('):src.index('def mapJ(')]
sub=sub.replace("res=norm(col(L,R))+rem","res=norm(col(L,R))+rem+normI*B('1e-16')")
sub=sub.replace('K=max(e[2].upper() for e in errs)','K=max(e[2].upper() for e in errs)+B("1e-12")')
need(sub.count("normI*B('1e-16')")==1 and sub.count('B("1e-12")')==1)
exec(sub,c.__dict__)
c.setup()
ctx.prec=405
import axis101 as a
c.solve=a.checked
net,ns=c.cart(1)
a.grids(net)
need(sum(ns)==1739)
for (i,k),tiles in net.items():
    need(all(t.err<B('5.1e-11') for t in tiles))
    if i==1:need(all(t.err<B('7e-12') for t in tiles if t.x==2))
print('PASS 1739 tiles, all errors below 5.1e-11, right tiles on x=2 below 7e-12')
a.cut(net)
A,T,E=c.local(net,B(233)/128+1,0,B(1)/8,-1,1)
need(E<B('4.4e-13'))
print('PASS delayed collar input below 4.4e-13')
# Include parameter errors in delayed data and use parameter intervals
# in the reduced residual and observable of the scalar collar.
s=src[src.index("def collar("):src.index("def ray(")]
s=s.replace("E0=10*E+tail","E0=10*E+tail+B('1e-16')")
s=s.replace("q=P([B('.88'),B('.05')])","global a,ch\n    a+=B(0,'2.1e-20');ch+=B(0,'2.1e-20')\n    q=P([B('.88'),B('.05')])")
need(s.count("B('1e-16')")==1 and s.count("2.1e-20")==2)
exec(s,c.__dict__)
c.collar(net)
need(a.calls==1783)
print("PASS 1783 steps with preconditioner norm below 34")
