"""Extra constructor stress tests. Run beside article 147 using python -B."""
import sys,random
from pathlib import Path
p=Path(__file__).resolve().parent.parent
d=p/"../article"
if not d.exists(): d=p/"edition"
sys.path.insert(0,str(d/"Notes"))
import pattern,tighter,dimension
if not __debug__:raise RuntimeError('Enable assertions')
random.seed(147)
for it in range(160):
    x=[]
    for z in range(random.randrange(1,58)):
        x.append((x[-1] if x else 0)+random.choice([2,2,2,4,6,2*10**random.randrange(20,101)]))
    y=list(x)+list(x)
    random.shuffle(y)
    a,prev=0,-5
    for z in x:
        if z-prev>=4:prev=z;a+=1
    for maker in [pattern,tighter]:
        assert maker.check(iter(y))==a+1
        assert maker.construct(iter(y))==maker.construct(x)
print('PASS 160 additional unsorted, duplicated and irregular distant supports in both schedules')
for j in [1,8,32,1000,5120]:print(j,dimension.dimension(j))
