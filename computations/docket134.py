"""Fail closed on separately computed stationary trajectories and pilot data."""
from pathlib import Path as P
from fractions import Fraction as F
import json,hashlib,re
from datetime import datetime,timedelta
assert __debug__
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def need(ok):
    if not ok:raise ValueError('invalid stationary evidence')
def upper(line,label,p):
    m=re.fullmatch(re.escape(label)+r' \[([0-9.e+-]+) \+/- ([0-9.e+-]+)\]',line)
    need(m)
    a,b=map(F,m.groups())
    need(0<b<a and a+b<F(1,10**p))
    return a+b
def unpack(i,N,L,s):
    high=L in (4401,6751)
    need((N,L) in [(489,2351),(2048,6751),(744,4401),(744,6751)])
    digits=4795 if not high else (11895 if L==6751 else 8655)
    p=2320 if high else 1600
    r=s.splitlines()
    need(len(r)==9 and r[0]==f'inputs {i} {N} {L} 21000 {digits}' and r[1]==f'raw {i} {L} {L}')
    upper(r[2],f'composed {i}',2350 if high else 1640)
    need(r[3].startswith('proposal 144 fold '))
    name,j,x,a,y,b=r[4].split()
    need(name=='position' and int(j)==i)
    a,b=int(a),int(b)
    need(-9000<=a<=0 and -9000<=b<=0)
    x,y=int(x)*F(2)**a,int(y)*F(2)**b
    need((y==0)==(2*i in (0,N)) and x*x+y*y<4)
    t,o,f=(upper(row,label,p) for row,label in zip(r[5:8],['terminal','ordinary','fold'],strict=True))
    need(r[-1]==f'PASS complete stationary path {i} {N} {L} 21000')
    return x,y,23900000000*o+11500000*t+4*f
def read(g,N,L,partial=False):
    ledger=g/'runs.jsonl'
    data={}
    names={'runs.jsonl'}
    for v in map(json.loads,ledger.read_text().splitlines()):
        i=v['i']
        need(type(i)==int and 0<=2*i<=N and i not in data)
        nm=v['file']
        need(re.fullmatch(fr'node-{i}-[0-9]+\.txt' if N!=2048 else f'path{i}.txt',nm))
        start,end=map(datetime.fromisoformat,[v['start'],v['end']])
        need(start<end and start.utcoffset()==end.utcoffset()==timedelta())
        f=g/nm
        need(sha(f)==v['sha'] and nm not in names)
        names.add(nm)
        need(v['ok'] is True and type(v['exit'])==int and v['exit']==0)
        s=f.read_text('ascii')
        data[i]=unpack(i,N,L,s)
        for z in [s[:-35],s.replace('position ','position 0 '),s.replace('21000','21001'),s.replace('fold [','fold ['+'99e-10 +/- 1e-12] bad ['),
                  s.replace('ordinary [','ordinary [1e-7 +/- 1e-9] #'),s.replace('PASS ','bad '),s.replace(str(L)+' 21000',str(L+2)+' 21000')]:
            try:unpack(i,N,L,z)
            except ValueError:continue
            raise ArithmeticError((i,'accepted mutation'))
    need(names=={q.name for q in g.iterdir()})
    if partial:
        need(N==2048 and set(data)=={0,512,1024})
    else:
        need(N in (489,744) and set(data)==set(range(N//2+1)))
    need(len(set(v[:2] for v in data.values()))==len(data))
    return dict(sorted(data.items()))
def weight(i,N):return 1 if 2*i in (0,N) else 2
def stats(data,N):
    p=1600 if N==489 else 2320
    need(sum(weight(i,N) for i in data)==N)
    mean=sum(weight(i,N)*v[2] for i,v in data.items())/N
    peak=max(v[2] for v in data.values())
    assert 0<mean<=peak<F(24000000000,10**p)
    return mean,peak
if __name__=='__main__':
    d=read(P('circle134'),489,2351)
    a,b=stats(d,489)
    def ceil(x):return -((-x.numerator*10**1620)//x.denominator)
    print('PASS measured representatives',len(d),'site pairs',len(d)*21000,'mutations rejected',len(d)*7)
    print('mean then peak rounded upward in units 1e-1620',ceil(a),ceil(b))
    for L in (6751,4401):
        try:unpack(0,744,L,next(P('circle134').glob('node-0-*')).read_text())
        except ValueError:continue
        raise ArithmeticError('mixed terminal')
    print("PASS incorrect order and terminal rejected")
