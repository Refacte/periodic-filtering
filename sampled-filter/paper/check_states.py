"""Roundoff-level stress tests for the mathematical proof in states.tex.

Use NumPy. These tests do not enclose transcendental quantities.
"""
import numpy as np
from math import exp, floor, ceil


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def mu(x):
    return 1+2*x/(1+2*x)


def test_rank():
    values = []
    for d in (2, 3, 4, 7, 14, 19, 31, 65):
        for B in (32*d, 33*d-1, 131*d+1):
            L = B//d
            for u in np.linspace(3.5, 4, 8):
                low = ceil(B*u-(2*d+.875)*L - 1e-10)
                high = floor(B*u-(2*d+.75)*L + 1e-10)
                assert high-low+1 >= L/16
                assert low>B and high+4*d*L<=6*B and high-low<L
                N = 2*d+1
                I = np.eye(N)
                S = np.eye(N,k=1)
                k = np.arange(N)
                v = mu(exp(-u))
                b = (7/240)*(2-v)*exp(-2*u)
                for j in {low, high}:
                    g = (u*B-j)/L-2*d
                    assert .75-1e-10<=g<=.875+1e-10
                    z = np.exp(-(j+(k[:,None]+k)*L)/B)
                    F = z/2+z*z
                    A = (-(7/240)*F*np.maximum(0,mu(z)-v))[:,::-1]
                    assert not np.tril(A,-1).any()
                    r = exp(L/B)
                    a = exp(g*L/B)
                    w = r*(r-a)/(a-1)
                    assert 0<w<exp(1)/3
                    assert np.max(abs(A@(I-r*S)@(I-r*r*S)+b*a*(a-1)*(I+w*S)))<1.e-14
                    values.append(np.linalg.svd(A,compute_uv=False)[-1]*d)
    print("Toeplitz tests", len(values), "range of d times sigma_min", min(values), max(values))


def test_poly():
    # Periodic FFT approximates the kernel convolution on the angular mesh.
    # Evaluation uses the corresponding cosine coefficients in Chebyshev form.
    errs = []
    n = 2**17
    theta = np.fft.fftfreq(n)*2*np.pi
    x = (1+np.cos(theta))/2
    for d in (2,3,4,5,7,8,11,16,24,32,64,128,256,512):
        M = 1+(d-2)//3
        kernel = (np.sinc(M*theta/(2*np.pi))/np.sinc(theta/(2*np.pi)))**6
        kernel /= kernel.sum()
        k = np.fft.rfft(kernel).real
        assert abs(k[3*(M-1)+1:]).max()<1.e-13
        for u in (3.5, 3.77129, 4.):
            v = mu(exp(-u))
            p = (7/240)*np.maximum(mu(x)-v,0)
            c = k[:d-1]*np.fft.rfft(p).real[:d-1]/n
            c[1:]*=2
            for B in set((d,3*d+1)):
                xx = np.exp(-np.arange(42*B+1)/B)
                pp = (7/240)*np.maximum(mu(xx)-v,0)
                P = np.polynomial.chebyshev.chebval(2*xx-1,c)
                assert np.min(P)>-1.e-12 and np.max(P)<p.max()+1.e-12
                error = (pp-P)**2
                leak = np.maximum(v-mu(xx),0)*P
                F = xx/2+xx*xx
                cost = (F[:-1]@(error[:-1]+error[1:]+leak[:-1]))/B
                errs.append(d**3*cost)
        print("d",d,"scaled sum over last six tests",min(errs[-6:]),max(errs[-6:]))
    print("Convolution tests",len(errs),"range of d^3 times summed residual",min(errs),max(errs))


if __name__=="__main__":
    test_rank()
    test_poly()
