"""Locate and verify the global minima in the remaining oriented center rows."""
from bandcheck121 import B,grid,M,at,ctx,der
from pathlib import Path
if not __debug__:raise RuntimeError
def x(m):return (64*(B(M)/m).sqrt()-35)/29
def audit():
    A=grid()
    ctx.prec=230
    last=13101
    for k in [1,*range(2,230,2)]:
        c=A[230+k]
        lo,hi=6550,745244
        while lo<hi:
            h=(lo+hi)//2
            if at(c,x(2*h+1))<at(c,x(2*h+3)):hi=h
            else:lo=h+1
        m=2*lo+1
        assert m==13101 if k<=26 else m>last
        assert m<=101151 and m%2==1
        last=m
        gaps=[at(c,x(j))-at(c,x(m)) for j in (m-2,m+2) if j>=13101]
        gap=min(gaps)
        assert gap>B("2.50e-15")
        print(k,m,gap.str(7),flush=True)
    assert last==101151
if __name__=='__main__':audit()
