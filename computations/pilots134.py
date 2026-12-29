"""Two matched real samples and one complex cross-check between the shorter terminal degrees. Pilot logs cannot certify a transform."""
from docket134 import *
from package543 import audit,run,validated
import tempfile
assert __debug__
def angles(g):
    data={}
    names={'runs.jsonl'}
    for v in map(json.loads,(g/'runs.jsonl').read_text().splitlines()):
        i=v['i']
        assert type(i)==int and i not in data and i in (0,186,372)
        assert v['ok'] is True and type(v['exit'])==int and v['exit']==0
        assert re.fullmatch(fr'node-{i}-[0-9]+[.]txt',v['file'])
        f=g/v['file']
        assert sha(f)==v['sha']
        start,end=map(datetime.fromisoformat,[v['start'],v['end']])
        assert start<end and start.utcoffset()==end.utcoffset()==timedelta()
        data[i]=unpack(i,744,4401,f.read_text('ascii'))
        names.add(f.name)
    assert set(data)=={0,186,372} and names=={f.name for f in g.iterdir()}
    return data
def dist(x,y):
    return abs(x[0]-y[0])+abs(x[1]-y[1])
def digits(x):
    if x==0:return 'identical'
    n=len(str(x.denominator))-len(str(x.numerator))
    while x>F(10)**(-n):n-=1
    while x<=F(10)**(-n-1):n+=1
    return str(n)
if __name__=='__main__':
    deep=P('deep134')
    # The strict verifier must refuse this partly cancelled older experiment.
    try:read(deep,2048,6751,True)
    except ValueError:pass
    else:raise ArithmeticError('accepted stopped control')
    h={}
    assert set(v.name for v in deep.iterdir())=={'path0.txt','path1024.txt','path512.txt','runs.jsonl'}
    records=[json.loads(z) for z in (deep/'runs.jsonl').read_text().splitlines()]
    assert sorted(q['i'] for q in records)==[0,512,1024]
    for row in records:
        i=row['i']
        assert row['file']==f'path{i}.txt'
        f=deep/row['file']
        assert row['sha']==sha(f)
        assert datetime.fromisoformat(row['start'])<datetime.fromisoformat(row['end'])
        if i==512:
            assert row['ok'] is False and row['exit']==4294967295
            assert sha(f)=='6a86dbf069d80872fb9c0320702a27762ec7508577614f0eb047f76943d9df15'
            print("EXCLUDED unfinished degree 6751 index 512 after raw stage, no position")
            continue
        assert row['ok'] is True and row['exit']==0
        h[i]=unpack(i,2048,6751,f.read_text('ascii'))
    a=angles(P('pilot134'))
    b=audit(P('fast134'),True)
    for i in (0,186,372):
        j=i*2048//744
        assert j*744==i*2048
        if j==512:
            assert max(a[i][2],b[i][2])<F('2.4e-2310')
            assert dist(a[i],b[i])<F('1e-1000')
            print('validated angle',i,'agreement 4401 vs 4001',digits(dist(a[i],b[i])))
            continue
        assert max(t[2] for t in (h[j],a[i],b[i]))<F('2.4e-2310')
        u,v=dist(h[j],a[i]),dist(a[i],b[i])
        assert max(u,v)<F('1e-1000')
        print('validated angle',i,'agreement powers of ten 6751 vs 4401 then 4401 vs 4001',digits(u),digits(v))
    g=P('block134')
    saved=audit(g)
    assert set(saved)=={0,1,93,186,279,371,372}
    assert all(saved[j]==b[j] for j in b)
    assert all(t[2]<F('2.4e-2310') for t in saved.values())
    print('PASS seven reusable paths. Additional angles 1, 93, 279, 371')
    from shutil import copytree
    with tempfile.TemporaryDirectory() as d:
        r=copytree(g,P(d)/'saved')
        run(r,1,0)
        assert audit(r)==saved
        try:validated(r)
        except ValueError:pass
        else:raise AssertionError('accepted 7/373')
    # Empty extension reuses exactly three trials. Refuse a transform and corruptions.
    with tempfile.TemporaryDirectory() as d:
        g=P(d)/'test'
        run(g,1,0)
        assert audit(g)==b
        for mutate in range(4):
            try:
                if mutate==0:validated(g)
                if mutate==1:
                    tmp=g/'path0.txt'
                    saved=tmp.read_bytes()
                    tmp.write_bytes(saved.replace(b'4001',b'4401'))
                    audit(g)
                if mutate==2:
                    tmp.write_bytes(saved)
                    (g/'extra').write_text('x')
                    audit(g)
                if mutate==3:
                    p=g/'inputs.json'
                    p.write_bytes(p.read_bytes().replace(b'4001',b'4401'))
                    audit(g)
            except ValueError:continue
            raise ValueError('partial or corrupt file accepted')
    print('PASS eight successful pilot paths, one excluded, empty extension and four rejections')
