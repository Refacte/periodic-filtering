"""Return and certify a rational compact test endpoint. Python 3.12, python-flint 0.9.
The long decimal is stored as the integer numerator in endpoint101.txt.
Only final sign inclusions and exact rational arithmetic determine acceptance.
"""
import sys,hashlib
from pathlib import Path
from flint import arb as A, ctx, fmpz

def need(x):
    if not x: raise ArithmeticError

def root_sign(x):
    return 4*(x/2).tanh()-x

def bracket():
    ctx.prec=350000
    D=fmpz(10)**100003
    # Newton proposes the central integer. Final signs are checked separately.
    x=A(383)/100
    for j in range(19):
        t=(x/2).tanh()
        x=(x-(4*t-x)/(1-2*t*t)).mid()
    k=(x*D).floor().unique_fmpz()
    need(k is not None)
    l,u=k-2,k+2
    need(38*D<10*l<10*u<39*D)
    need(root_sign(A(l)/D)>0 and root_sign(A(u)/D)<0)
    p=l-10
    need(250*p>291*D and 0<u-l<=10 and l-p==10 and u-p<100)
    return D,l,u,p
if __name__=='__main__':
    sys.set_int_max_str_digits(110000)
    D,l,u,p=bracket()
    raw=(str(p)+'\n').encode('ascii')
    need(len(raw)==100005 and fmpz(raw.decode().strip())==p)
    path=Path('endpoint101.txt')
    if '--write' in sys.argv:path.write_bytes(raw)
    need(path.read_bytes()==raw)
    print("PASS rational endpoint p/10^100003 with 100004 numerator digits")
    print("PASS 10/10^100003 < critical gap < 14/10^100003")
    print("PASS numerator file SHA256",hashlib.sha256(raw).hexdigest())
