"""Optional narrower coordinate intervals, using the same last-iterate proof.
For precision-1131 sampling use this instead of the standard writer at every point.
"""
import fast122 as fast
from pathlib import Path
import grid121 as grid
import sys
from reconstruct121 import parse,ctx,B
if not __debug__:raise RuntimeError('enable assertions')
def adjusted(module,start,stop,changes):
    s=Path(module.__file__).read_text(encoding='utf8')
    s=s[s.index(start):s.index(stop)]
    for x,y in changes:
        assert s.count(x)==1,x
        s=s.replace(x,y)
    return s
ns=dict(vars(grid))
exec(adjusted(grid,'def setup(','def run(',[('1e-1150','1e-1153')]),ns)
state=dict(vars(fast),setup=ns['setup'])
exec(adjusted(fast,'def sweep(','if __name__',[
    ('1e-1130','1e-1154'),('1e-1120','1e-1135'),('1e-1106','1e-1131'),
    ('1e-1107','2e-1132'),('1.02e-1106','1.02e-1131'),('1114,more','1150,more')]),state)
def run(i,models):
    s=state['run'](i,models)
    ctx.dps=1260
    x=parse(s,i)
    assert max(x.real.rad(),x.imag.rad())<B('1.02e-1131')
    return s
if __name__=='__main__':
    print(run(int(sys.argv[1]),fast.chartlib.model()),end='')
