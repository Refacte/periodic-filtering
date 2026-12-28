"""Compare stored finite diagnostics, including their failed tail tests.
No claim about rounding enclosures or the true coefficients.
"""
from ReadGrowth107 import read
from decimal import localcontext
from pathlib import Path
import sys
def main(p):
    with localcontext() as c:
        c.prec=105
        a,b=[read(p/('coeff108-'+str(l)+'.txt')) for l in [720,1150]]
        print('DIAGNOSTIC 720 vs 1150. Absolute difference divided by the larger magnitude.')
        for i,tag in enumerate(['original','one cut','two cuts']):
            print(tag)
            for n in [30,40,50,55,60,62,64,66,68,70,72,74,75,76]:
                v,w=a[i][n],b[i][n]
                err=abs(v-w)/max(abs(v),abs(w))
                print(n,format(v,'.10e'),format(w,'.10e'),format(err,'.3e'))
        assert a[0][76]>0>b[0][76]
        assert all((-1)**n*b[0][n]<0 for n in range(3,77))
        assert all((-1)**n*a[0][n]<0 for n in range(3,76))
        print('Confirmed disagreement in sign at 76. Only finite midpoint data.')
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('trial108'))
