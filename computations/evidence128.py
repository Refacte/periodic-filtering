"""Read all raw logs as exact decimal intervals and dyadic proposals.
Does not run the path solver. Repeat the two ball-based readers separately."""
from pathlib import Path
import re,sys,csv,hashlib,datetime,json
from fractions import Fraction as Q
if not __debug__:raise RuntimeError
root=Path('circle128')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def require(x):
    if not x:raise ValueError('failed evidence test')
def when(t):
    d=datetime.datetime.fromisoformat(t)
    require(d.utcoffset()==datetime.timedelta())
    return d
def arg(a,prefix):
    require(a.startswith(prefix))
    v=a[len(prefix):]
    # Parse both endpoints as rational numbers, without a floating-point underflow.
    m=re.fullmatch(r'\[([0-9.e+-]+) \+/- ([0-9.e+-]+)\]',v)
    if m:
        x,r=map(Q,m.groups())
        require(0<=r<x)
        return x+r
    require(Q(v)>0)
    return Q(v)
def check(i,r,data):
    a=data.decode('utf-8-sig').splitlines()
    require(len(a)==5 and a[0].startswith('proposal 144 fold '))
    require(a[1].startswith('position matches '))
    j,m,e,n,f=map(int,a[1].split()[2:])
    k,p,b,u,c=map(int,r)
    require(i==j==k and m*Q(2)**e==p*Q(2)**b and n*Q(2)**f==u*Q(2)**c)
    R=arg(a[2],'incoming upper bound ')
    F=arg(a[3],'fold upper bound ')
    require(max(R,F)<Q('1e-1171'))
    require(a[4]==f'PASS stricter final residual at node {i}')
    return R,F
rec=[json.loads(l) for l in (root/'runs.jsonl').read_text().splitlines()]
assert len(rec)==213 and {r['i'] for r in rec}==set(range(215))-{0,53}
def path(i):return root/f'pilot{i}v127.txt'
for r in rec:
    assert r['ok'] is True and r['exit']==0 and r['digest']==sha(path(r['i']))
    assert when(r['end'])>when(r['start']) and r['seconds']>0
for i in (0,53):assert path(i).read_bytes()==Path(path(i).name).read_bytes()
p=Path('positions124.csv')
assert sha(p)=='4efe5e76e84709bc9b84e636bfa11264264fb8ca9408ad8c49eb717363e0de9c'
rows=list(csv.reader(p.read_text().splitlines()))[1:]
assert len(rows)==215
results=[]
for i,r in enumerate(rows):
    data=path(i).read_bytes()
    results.append(check(i,r,data))
    fail=data.splitlines()
    fail[2]=b'incoming upper bound [1e-1172 +/- 1e-1170]'
    for bad in (data.replace(b'PASS ',b'FAIL '),b'\n'.join(fail),data[:-80]):
        try:check(i,r,bad)
        except (ValueError,IndexError):continue
        raise AssertionError(i)
def ceil_hi(x):return -((-x.numerator)//x.denominator)
print('PASS 213 zero exits and digests, two pilot identities, 215 exact positions and raw residuals')
print('PASS 645 negative controls')
def avg(X):return (2*sum(X)-X[0])/429
R,F=zip(*results)
for v,label in ((R,'incoming'),(F,'fold')):
    print(label,'max index',v.index(max(v)),'max and weighted mean in 1e-1185 ceiling',
          ceil_hi(max(v)*10**1185),ceil_hi(avg(v)*10**1185))
assert avg(R)>Q('1.68e-1173')
print('Original mean bound does not meet the test for 261')
from more128 import indices
extra=Path('refined128')
rr=[json.loads(l) for l in (extra/'runs.jsonl').read_text().splitlines()]
assert len(rr)==len(set(indices))==len(indices)==27 and {r['i'] for r in rr}==set(indices)
assert all(0<i<215 for i in indices)
A=list(R)
D=[]
def newer(i,lines):
    require(len(lines)==6 and lines[0].startswith('proposal 144 fold '))
    require(lines[1]==path(i).read_text(encoding='utf-8-sig').splitlines()[1])
    require(lines[2].startswith('position refined '))
    j,a,b,c,d=map(int,lines[2].split()[2:])
    k,u,e,v,h=map(int,rows[i])
    require(i==j==k)
    delta=(a*Q(2)**b-u*Q(2)**e)**2+(c*Q(2)**d-v*Q(2)**h)**2
    require(delta<Q('1e-2330'))
    x=arg(lines[3],'incoming upper bound ')
    y=arg(lines[4],'fold upper bound ')
    require(max(x,y)<Q('1e-1176'))
    require(lines[-1]==f'PASS refined node {i}')
    return x,y,delta
for r in rr:
    i=r['i']
    t=extra/f'refine{i}.txt'
    assert r['ok'] is True and r['exit']==0 and r['digest']==sha(t)
    assert when(r['end'])>when(r['start'])
    lines=t.read_text().splitlines()
    D.append(newer(i,lines))
    for z in (lines[:2]+[f'position refined {i} 7 0 0 0']+lines[3:],
              lines[:3]+['incoming upper bound 1e-1176']+lines[4:],lines[:-1]):
        try:newer(i,z)
        except (ValueError,IndexError):continue
        raise AssertionError(i)
    A[i]=Q('1e-1175')
assert Q(1,2)/(1-Q('6381510e-12'))<Q('.501')
assert Q('.501')*Q('1e-1165')+23900000000*Q('1e-1176')<23900000000*Q('1e-1175')
assert max(A)<Q('1e-1171') and avg(A)<Q('1.68e-1173')
charge=23900000000*avg(A)+4*Q('1e-1171')+11500000*Q('3e-1172')
assert charge<Q('3.429e-1163')<Q('4.05e-1163')
print('PASS 27 separate refinements, exact dyadic shift test and 81 negative controls')
print('refined residual, fold ceilings in 1e-1210 and squared position shift in 1e-2360',
      *[ceil_hi(max(col)*10**b) for col,b in zip(zip(*D),[1210,1210,2360])])
print('effective mean ceiling in 1e-1185',ceil_hi(avg(A)*10**1185))
print('PASS exact mean test with additional terminal premise, charge ceiling in 1e-1170',ceil_hi(charge*10**1170))
import witness128
assert Path("../lean/arithmetic128/Measured128.lean").read_bytes()==witness128.source().encode()
print("PASS complete integer input to Lean regenerated from all recorded decimal endpoints and dyadic shifts")
import next128
next128.partial(D)
