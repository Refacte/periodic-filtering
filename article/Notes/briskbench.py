"""Optional cold timing comparison. Standard library plus python-flint for blocked tests."""
from time import perf_counter
from statistics import median
import platform,sys
from fractions import Fraction as Q
import bridge,brisk,ladder,blocked

def run():
    if not __debug__:raise RuntimeError('enable assertions')
    print(platform.machine(),sys.version.split()[0],"cold medians, three trials, ms")
    for m in (32,64,96,128,160,208):
        times=[[] for _ in range(3)]
        for rep in range(3):
            ref=None
            for i in ((rep+j)%3 for j in range(3)):
                if m>128 and i==2:continue
                bridge.table.cache_clear()
                ladder.table.cache_clear()
                t=perf_counter()
                z=(bridge.table,ladder.table,blocked.table)[i](m)
                times[i].append(1000*(perf_counter()-t))
                if ref is not None:assert ref==z
                ref=z
        print('m',m,'old/ladder/blocked',*[round(median(v),4) if v else '-' for v in times],flush=True)
    for J,b in ((10000,48),(1000000,72),(24000,128),(50000,240),(80000,400)):
        vals,stats={},{}
        times=[[],[]]
        for rep in range(3):
            for i in (rep%2,1-rep%2):
                bridge.table.cache_clear()
                ladder.table.cache_clear()
                z=stats[i]={}
                t=perf_counter()
                vals[i]=(bridge.bridge,brisk.brisk)[i](Q(4,3),J,b,z)
                times[i].append(1000*(perf_counter()-t))
                a,c=vals[i]
                assert c/a-1<=Q(1,1<<b)
            assert max(u for u,v in vals.values())<=min(v for u,v in vals.values())
        print(J,b,'old/new ms',*[round(median(v),4) for v in times],
              'precision',*[s['D'] for s in stats.values()],
              'calls',*[s['updates'] for s in stats.values()],
              'relative',*[float(c/a-1) for a,c in vals.values()],flush=True)
    print("PASS matched request and table identity")
if __name__=='__main__':run()
