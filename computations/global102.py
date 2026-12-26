"""Independent integer certificate for the saved numerator of Theorem 90.
Python and python-flint. The only FLINT type used is the exact integer fmpz.
Uses no floating point, transcendental routines, or Newton approximations.
"""
from pathlib import Path
from flint import fmpz
import hashlib

def require(ok):
    if not ok:
        raise ArithmeticError('failed certificate')

def exp_bracket(q,d,bits=335000,k=600,n=600):
    """Return integers L,H,U with L/U <= exp(q/d) <= H/U."""
    require(0<q<(d<<k) and n>=2 and bits>0 and k>=0)
    U=fmpz(1)<<bits
    lo=(q<<bits)//(d<<k)
    hi=lo+1
    L=H=a=b=U
    for j in range(1,n+1):
        a=((a*lo)>>bits)//j
        b=(((b*hi+U-1)>>bits)+j-1)//j
        L+=a
        H+=b
    # For y=q/(d*2^k)<1 the uncomputed sum is at most t_n/n <= t_n.
    H+=b
    for _ in range(k):
        L=(L*L)>>bits
        H=(H*H+U-1)>>bits
    require(0<L<=H)
    return L,H,U

def sign(q,d):
    require(0<q<4*d)
    l,h,u=exp_bracket(q,d)
    threshold=(4*d+q)*u
    if (4*d-q)*l>threshold: return 1
    if (4*d-q)*h<threshold: return -1
    raise ArithmeticError('inconclusive sign enclosure')

if __name__=='__main__':
    data=Path(__file__).with_name('endpoint101.txt').read_bytes()
    require(len(data)==100005 and data[-1:]==b'\n' and data[:-1].isdigit())
    p=fmpz(data[:-1].decode('ascii'))
    D=fmpz(10)**100003
    require(38*D<10*p and 10*(p+14)<39*D and 250*p>291*D)
    require(sign(p+12,D)==1 and sign(p+13,D)==-1)
    print("PASS exact integer exp brackets, 335000 bits, 600 terms after 1, 600 squares")
    print("PASS 12 < 10^100003 * lambda_c - p < 13")
    print("PASS proposed integer k = p+12 is the true floor, adjoining larger grid point fails as a lower bound")
    print("PASS numerator file SHA256",hashlib.sha256(data).hexdigest())

    b=38300160963090749627
    require(6*D < 10**21*(p+12)-100*b*D and 10**21*(p+13)-100*b*D < 7*D)
    print('PASS 6e-21 < lambda_c - 3.8300160963090749627 < 7e-21')
