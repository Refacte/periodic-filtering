"""Verify all ledger rows, exact ordinates, decimal radii and the two observation charges."""
from fractions import Fraction as Q
from pathlib import Path as P
from datetime import datetime,timedelta
import json,sys,re,csv,hashlib
from more128 import indices
assert __debug__
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
src=P('positions124.csv')
assert digest(src)=='4efe5e76e84709bc9b84e636bfa11264264fb8ca9408ad8c49eb717363e0de9c'
positions=list(csv.reader(src.read_text().splitlines()))[1:]
assert len(positions)==215 and len(set(indices))==27
def check(x):
    if not x:raise ValueError("bad evidence")
def pair(i,row):
    j,m,e,n,f=map(int,row)
    check(i==j and -5000<=e<=0 and -5000<=f<=0 and (i!=0 or n==0))
    return m*Q(2)**e,n*Q(2)**f
def upper(line,name):
    match=re.fullmatch(name+r' upper bound \[([0-9.e+-]+) \+/- ([0-9.e+-]+)\]',line)
    check(match)
    a,b=map(Q,match.groups())
    check(0<b<a)
    return a+b
def parse(i,data):
    v=data.decode('ascii').splitlines()
    check(len(v)==7 and v[0].startswith('proposal 144 fold ') and v[6]==f'PASS validated node {i}')
    check(v[1].startswith('position matches ') and v[2].startswith('position refined '))
    old=pair(i,v[1].split()[2:])
    check(old==pair(i,positions[i]))
    xy=pair(i,v[2].split()[2:])
    h=sum((x-y)**2 for x,y in zip(xy,old))
    T,R,F=(upper(l,k) for l,k in zip(v[3:6],['terminal','incoming','fold'],strict=True))
    check(max(R,F)<Q('1e-1180') and T<Q('1e-1176') and h<Q('1e-1165')**2)
    return R,T,F,h,xy
def audit(root,complete=True,mutate=True):
    entries=list(map(json.loads,(root/'runs.jsonl').read_text().splitlines()))
    files=set()
    d={}
    for r in entries:
        i=r['i']
        check(type(i)==int and i in range(215) and r['required'] is (i not in indices))
        name=r['file']
        check(re.fullmatch(f'trial-{i}-[0-9]+.txt',name) and name not in files)
        files.add(name)
        path=root/name
        start,end=map(datetime.fromisoformat,[r['start'],r['end']])
        check(start<end and start.utcoffset()==end.utcoffset()==timedelta())
        check(r['sha']==digest(path))
        if r['ok'] is False:
            check(r['exit']!=0)
            continue
        check(i not in d and r['ok'] is True and type(r['exit'])==int and r['exit']==0)
        data=path.read_bytes()
        d[i]=parse(i,data)
        if mutate:
            v=data.splitlines()
            for row in [data[:-50],data.replace(b'PASS ',b'fail '),data.replace(b'position matches ',b'position matches 8'),
                        b'\n'.join(v[:3]+[b'terminal upper bound [1e-1210 +/- 1e-1160]']+v[4:]),
                        b'\n'.join(v[:4]+[b'incoming upper bound [1e-1179 +/- 1e-1222]']+v[5:])]:
                try:parse(i,row)
                except ValueError:continue
                raise AssertionError(i)
    if complete:
        check(set(d)==set(range(215)) and {p.name for p in root.iterdir()}==files|{'runs.jsonl'})
        check(len(set(v[-1] for v in d.values()))==215)
        check(len([i for i in d if i not in indices])==188)
    return dict(sorted(d.items()))
def price(v):
    R,T,F=v[:3]
    return 23900000000*R+11500000*T+4*F
def scaled(x,e):
    return (x.numerator*10**e+x.denominator-1)//x.denominator
def describe(d):
    print('successful rows',len(d),'required',len(set(d)-set(indices)))
    for name,f,e in [('regular',lambda v:v[0],1221),('terminal',lambda v:v[1],1218),('fold',lambda v:v[2],1220),('shift squared',lambda v:v[3],2336),('stripped',price,1212)]:
        x,i=max((f(v),i) for i,v in d.items())
        a=sum((1 if i==0 else 2)*f(v) for i,v in d.items())/(2*len(d)-int(0 in d))
        print(name,'peak index',i,'peak <=',scaled(x,e),'mean <=',scaled(a,e),'units 1e-'+str(e))
if __name__=='__main__':
    d=audit(P(sys.argv[1] if len(sys.argv)>1 else 'circle129'))
    describe(d)
    assert max(v[3] for v in d.values())<Q('6.8e-1167')**2
    assert max(map(price,d.values()))<Q('4e-1208')
    assert Q('.501')*Q('6.8e-1167')+Q('4e-1208')<Q('3.429e-1167')
    print('PASS old positions, new positions, five corruptions per node and both upper prices')
