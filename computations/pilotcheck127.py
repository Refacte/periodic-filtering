"""Validate retained pilot readings and Theorem 262 arithmetic. This reader does
not regenerate any solver path. Optional argument is a directory of all 215 logs.
Run residual127.py i > DIR/pilot{i}v127.txt separately for a new proof.
"""
from flint import ctx,arb as B
from pathlib import Path as P
from math import factorial
import csv,io,contextlib,sys
if not __debug__:raise RuntimeError
ctx.dps=1320
positions=list(csv.reader(P('positions124.csv').read_text().splitlines()))[1:]
assert len(positions)==215
assert len(sys.argv)<=2
pilot=len(sys.argv)==1
root=P('.') if pilot else P(sys.argv[1])
def check(i):
    lines=(root/f'pilot{i}v127.txt').read_text(encoding='utf-8-sig').splitlines()
    assert len(lines)==5 and lines[0].startswith('proposal 144 fold ')
    pre='position matches '
    assert lines[1].startswith(pre)
    nd,a,x,b,y=map(int,lines[1][len(pre):].split())
    nd1,c,z,d,w=map(int,positions[i])
    assert nd1==nd==i
    assert B(a)*B(2)**x==B(c)*B(2)**z and B(b)*B(2)**y==B(d)*B(2)**w
    for j,p,bound in [(2,'incoming upper bound ','1e-1148'),(3,'fold upper bound ','1e-1138')]:
        assert lines[j].startswith(p) and 0<=B(lines[j][len(p):])<B(bound)
    assert lines[4]=='PASS stricter final residual at node '+str(i)
for i in ([0,53] if pilot else range(215)):check(i)
print('PASS retained pilot evidence at 0 and 53 only' if pilot else 'PASS 215 residual logs and exact positions')
assert B(2)*B('.004')+B('.1')*B('1.087')<B('1.087')
# Repeat the node sum with the measured proposals and compare the printed
# constants to the directed enclosures including replacement and alias costs.
src=P('samplecheck127.py').read_text()
src=src[:src.index('    tol=(X-cost)')].replace('range(251,256)','range(251,255)')
src+='    results.append((X,cost,fac/r**k))\n'
results=[]
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(src,'samplecheck127.py','exec'),dict(results=results))
assert len(results)==4
for n,(X,cost,amp),(m,g,t,u) in zip(range(251,255),results,[
 ('28.55057','.000000358','8.27e1122','28.54'),
 ('28.28403','.000117','1.031e1127','28.28'),
 ('28.02452','.03805','1.281e1131','27.98'),
 ('27.77181','12.765','1.584e1135','14.90')]):
    assert X>B(m) and cost<B(g) and amp<B(t) and B(m)-B(g)-B(t)*B('6.33e-1137')>B(u)
    print('PASS conditional last step',n,'lower',u)
