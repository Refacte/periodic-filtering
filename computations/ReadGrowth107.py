"""Tabulate agreement of two finite shifts. No validated radii.
Use the 55-digit exports from deeper107.py, in the chosen directory.
A second substitution checks for dependence on the large analytic term.
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
from math import factorial as fac, comb
import sys
def analytic_change(B,U):
    # w -> eps = s*w/(1-(2-s/U)*w + w^2).
    # Branch values at w=-1,1 are -R,U. U is a tunable diagnostic.
    R=D('.202895118378028313227956117889631423226642102991373220785019')
    c=4*R*U/(R+U)
    b=2-c/U
    n=len(B)
    z=[D(0)]*n
    for i in range(1,n):
        z[i]=((c if i==1 else D(0))+b*z[i-1]-(z[i-2] if i>1 else 0))
    out=[D(0)]*n
    for coeff in reversed(B):
        out=[coeff]+[sum((out[k-j]*z[j] for j in range(1,k+1)),D(0)) for k in range(1,n)]
    return out
def read(path):
    v=[(D(0),D(0))]
    for line in path.read_text().splitlines():
        j,a,b=line.split()
        if int(j)!=len(v):raise ValueError('order')
        v.append((D(a),D(b)))
    B,Z=zip(*v)
    return B,Z,analytic_change(B,D('.9'))
def main(path):
    with localcontext() as c:
        c.prec=92
        a,b=(read(path/('coeff107-'+str(N)+'.txt')) for N in (337,476))
        print('DIAGNOSTIC ONLY. Relative discrepancies compare two lengths at one fixed jet.')
        for name,s,t in zip(('original','single-cut substitution','two-cut substitution with U=.9'),a,b):
            print(name,'order     shift 337     shift 476     discrepancy / larger magnitude')
            for j in [3,10,20,30,40,45,50,55,60,65,70,75,80,85]:
                print(j,format(s[j],'.10e'),format(t[j],'.10e'),format(abs(s[j]-t[j])/max(abs(s[j]),abs(t[j])),'.3e'))
        R=D('.202895118378028313227956117889631423226642102991373220785019')
        print('order, paired apparent exponents n(1+R B_n/B_(n-1)), longer amplitude')
        for j in [10,20,30,40,50,60,65,70,75,80,85]:
            print(j,*['%.8g'%float(j*(1+R*row[0][j]/row[0][j-1])) for row in (a,b)],
                  '%.8g'%float(-b[0][j]*(-R)**j*4**j*(2*j-1)/comb(2*j,j)))
        for j in [40,50,60,70,80,85]:
            print('original longer order',j,'ratio %.8f'%float(b[0][j]/b[0][j-1]),
                'finite factorial-normalized inverse root %.8f'%float((D(fac(j))/abs(b[0][j]))**(D(1)/j)))
        print('55 decimal digits were saved per coefficient. Further cancellation or a common systematic error can obscure the true signs.')
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('trial107'))

