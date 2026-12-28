"""Check degree-by-degree overlap of two computations and exercise a failed inclusion."""
from family119 import enclose,kernels,get,B
from pathlib import Path
import re
if not __debug__:raise RuntimeError('Enable assertions')
data=get()
base=kernels()
lines=Path('recover119.log').read_text().splitlines()
assert len(lines)==466
for m,start in [(21000,3),(13100,236)]:
    q=1/B(m)
    assert lines[start-2].startswith('PASS physical site '+str(m)+' ')
    a,b=enclose(q,q,data,base,coefficients=True)
    for k,line in enumerate(lines[start:start+230]):
        assert line.startswith(str(k)+' ')
        left,right=map(B,re.findall(r'\[[^\]]+\]',line))
        assert (a[k]/B(m).sqrt()).overlaps(left) and (b[k]/B(m).sqrt()).overlaps(right), (m,k,line)
    print('PASS site',m,'460 two-method overlaps')
assert enclose(q,q,data,base,attempts=0) is False
print('PASS forced failed interval closure returns False for subdivision')
