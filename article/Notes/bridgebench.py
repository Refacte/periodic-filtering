"""Local matched-target benchmark. Cold includes construction of the table."""
from time import perf_counter, process_time
from statistics import median
from bridge import bridge,table,Q
from phasefast import solve,_coeff
from inverse import inverse
import sys, platform

def run():
    print(sys.version.split()[0],platform.machine(), 'median of three, milliseconds wall / CPU, t=4/3')
    for j,b in [(200,48),(10000,48),(30000,64),(100000,80),(1000000,72)]:
        groups={}
        records={}
        for rep in range(3):
            def trial(name):
                table.cache_clear()
                _coeff.cache_clear()
                t=Q(4,3)
                stats={}
                if name=='warm':bridge(t,j,b)
                w=perf_counter()
                s=process_time()
                if name in ('cold','warm'):
                    a,c=bridge(t,j,b,stats)
                    e=0
                else:
                    st=[0,0,0]
                    a,c,e=(solve(t,j,b,'auto',st) if name=='auto' else inverse(t,j,b,'plain',st))
                    stats=dict(singles=st[0],blocks=st[1],trials=st[2])
                wall,cpu=perf_counter()-w,process_time()-s
                assert e==0 and 0<a<=c<=a*(1+Q(1,1<<b))
                if name in records:assert records[name]==(a,c,stats)
                records[name]=(a,c,stats)
                groups.setdefault(name,[]).append((1000*wall,1000*cpu))
            order=['cold','warm','auto','direct'] if j<=100000 else ['cold','warm','auto']
            for name in order[rep:]+order[:rep]:trial(name)
        assert max(a for a,c,_ in records.values())<=min(c for a,c,_ in records.values())
        for name in groups:
            a,c,st=records[name]
            print(j,b,name,*[round(median(x),4) for x in zip(*groups[name])],float(c/a-1),st,flush=True)
    print('PASS matched tolerance and nonempty intersections')
if __name__=='__main__':
    if not __debug__:raise RuntimeError("enable assertions")
    run()
