"""Check the proposed turns without any polynomial interpolation."""
from familycheck120 import B,ctx,kernels,get,value
from pathlib import Path
if not __debug__:raise RuntimeError
def verify():
    data=get()
    base=kernels()
    ctx.prec=230
    a=[(int(l.split()[0]),int(l.split()[1])) for l in Path("turn122.log").read_text().splitlines()[1:]]
    assert [k for k,m in a]==[1]+list(range(2,229,2))
    assert all(m==13101 for k,m in a[:14])
    assert a[14]==(28,13359) and a[-1]==(228,101151)
    assert all(i[1]<j[1] for i,j in zip(a[13:],a[14:]))
    U={v for k,m in a for v in [m-2,m,m+2] if v>=13101}
    val={}
    for m in sorted(U):
        assert m%2==1
        u=(B(13100)/m).sqrt()
        assert B(3)/32<u<1
        val[m]=value(u,data,base)[230:]
    pairs=[]
    for k,m in a:
        for l in [m-2,m+2]:
            if l>=13101:
                gap=val[l][k]-val[m][k]
                assert gap>B('2.50e-15')
                pairs.append((gap,k,m,l))
    v,k,m,l=min(pairs)
    assert (k,m)==(202,89729)
    print('PASS direct values',len(U),'comparisons',len(pairs),'minimum',k,m,l,v.str(8))
if __name__=='__main__':verify()
