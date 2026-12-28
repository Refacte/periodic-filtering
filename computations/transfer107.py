"""Finite exact tests of the transfer and coefficient identities. Uses Python 3.12."""
from fractions import Fraction as Q
from math import comb, factorial as fac, prod


def test_nested():
    def T(n,p):
        return Q(1, 2**p * fac(p) * prod(2*n-2*i-1 for i in range(1,p+1)))
    def c(m):
        return Q(comb(2*m,m),4**m*(2*m-1))
    def q(m,k):
        if k>m: return Q(0)
        return Q(2**(k-1)*comb(2*m-k-1,m-k),comb(2*m-2,m-1))
    paths = moments = 0
    for n in range(2,24):
        # Direct cumulative masses, in contrast to the closed product.
        direct = [Q(1)]+[Q(0)]*(n-1)
        for m in range(n,n+16):
            for p in range(1,n):
                direct[p] += direct[p-1]/((2*m-2*p-1)*(2*m-2*p+1))
                close = T(n,p)*prod(Q(2*(m-n+i),2*m-2*i+1) for i in range(1,p+1))
                assert direct[p] == close
                paths += 1
        # Direct coefficient extraction of U^k via U^2=2U-x.
        prev = [Q(1)]+[Q(0)]*n
        cur = [Q(0)]+[c(m) for m in range(1,n+1)]
        old = [Q(1)]*n
        for k in range(1,8*n+10):
            assert cur[n]==c(n)*k*q(n,k)
            prev,cur = cur, [Q(0)]+[2*cur[j]-prev[j-1] for j in range(1,n+1)]
            error = k*q(n,k)
            for p in range(1,min(n,(k+1)//2)):
                error -= (-1)**(p-1)*T(n,p-1)*fac(k)/fac(k-2*p+1)
                scale = (-1)**p*T(n,p)*fac(k)/fac(k-2*p-1)
                damp = error/scale
                assert 0<damp<=old[p]
                old[p]=damp
                moments+=1
    print('PASS cumulative masses',paths,'monomial dampings',moments)


def test_phase():
    nmax = 24
    def product(f,g):
        return [sum(f[k]*g[j-k] for k in range(j+1)) for j in range(nmax+1)]
    phi = [Q(1,j+1) for j in range(nmax+2)]
    recip = [Q(1)]
    for j in range(1,nmax+2):
        recip.append(-sum(phi[k]*recip[j-k] for k in range(1,j+1)))
    minuspsi = [-x for x in recip[1:]]
    assert minuspsi[:2]==[Q(1,2),Q(1,12)]
    # Array D[l][j] is [z^j t^l] phi(z)*exp(-t psi(z)).
    D = [phi[:nmax+1]]
    for l in range(1,nmax+1):
        D.append([s/l for s in product(D[-1],minuspsi)])
    for l in range(1,nmax+1):
        assert D[l][0]==Q(1,2**l*fac(l))
        assert D[l][1]==D[l][0]/2+D[l-1][0]/12
    # Input h^m for each m>=1. Compare the transform after substitution
    # with the integrated series. The source Borel monomial is t^(m-1)/(m-1)!.
    phi_power = phi[:nmax+1]
    phases = transfers = 0
    for m in range(1,nmax+1):
        phi_power = product(phi_power,phi)
        for n in range(m,nmax+1):
            direct = phi_power[n-m]
            integral = sum(D[l][n-m-l]*fac(m-1+l)/fac(m-1) for l in range(n-m+1))
            assert direct==integral
            j = n-m
            weight = direct*fac(m-1)/fac(n-1)
            assert 0<=weight<=Q(j+1,fac(j))
            assert abs(weight-Q(1,2**j*fac(j)))<=Q((j+1)*(j*j+j),n*fac(j))
            phases += 1
            transfers += 1
    print('PASS mesh bounds',phases,'derivative Borel transfer coefficients',transfers)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    test_nested()
    test_phase()
