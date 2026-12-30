"""Recreate only the tail proposal. Use Extra.py for full verification."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
root=Path(__file__).resolve().parent
if root.name=='review':sys.path.insert(0,str(root.parent/'edition'/'Notes'))
else:sys.path.insert(0,str(root.parent/'../article'/'Notes'))
from adapt import propose
if not __debug__:raise RuntimeError("enable assertions")
def run():
    def record(name):return json.loads((root/(name+'.json')).read_bytes())
    data=record('Prefix50')['inputs']
    k=data['k']
    y=propose(data['poles'],k,k-11,178,4,[k],145,'1e-100',point='half-line')
    for m in (50,68):
        c=record('Prefix%d'%m)['inputs']
        w=c['w'];positions=w['heights']
        def dist(j):return abs(Q(y[j+11])-Q(positions[j+k-w['start']]))
        j=min(range(8,74),key=dist)
        print(m,j,float(dist(j)))
        w['heights']=positions[:k-w['start']+j]+y[11+j:]
        w['mix']='1e-430' if m==50 else '1e-560'
        s=record('Splice%d'%m)
        assert s['offset']==j and s['inputs']==c
    print("PASS recreated both proposed joined records")
if __name__=='__main__':run()
