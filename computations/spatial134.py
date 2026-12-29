"""Shorter full order 543 on the same spatial interval. Includes unsigned fallback."""
import compact134 as c
from flint import arb as B
from inspect import getsource
assert __debug__
c.w.inputs()
ns=dict(vars(c.w))
s=getsource(c.w.seed)
assert s.count('1e34')==2 and s.count('roots(300)')==1
exec(s.replace("1e34","1e91").replace("roots(300)","roots(445)"),ns)
a=ns['seed'](91,176)
assert c.grouped(a,4001,'.001548','.02464')<B('.199')
src=getsource(c.cert)
for u,v in [('7.58e-31','1.02e-32'),('4.33e-30','5.9e-32'),('2.19e-9','3.0e-11'),('1.25e-8','1.7e-10')]:
    assert src.count(u)==1
    src=src.replace(u,v)
ns=vars(c).copy()
exec(src,ns)
ns['cert']((4001,543,'.001548','.02464','.199','.204','.02462','.325',1300,'1e-350'))
print('PASS use the same three caps and the 744-node transform as for 4401')

