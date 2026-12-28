"""Exact checks for both supplements to MomentReview132.md.

Part 1 verifies the finite integer steps of the spacing argument.
Part 2 is a finite diagnostic for the estimator and recurrence only.
It does not establish the universal recurrence or solve any physical system.
No third-party dependencies or input files.
"""
from fractions import Fraction as Q
from math import comb, factorial
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def falling(n, j):
    return factorial(n) // factorial(n-j)


def spacing():
    # Large N comparison at the worst endpoint N=12, using pi < 22/7.
    assert 49 * Q(119, 144) > (2*Q(22, 7))**2
    assert Q(47, 4) < 12
    cases = [(20,60), (43,91), (69,124), (96,158), (126,192),
             (156,227), (187,262), (219,298)]
    for n, (a, b) in enumerate(cases, 4):
        def evaluate(x):
            return sum((-10)**j * comb(n-2, j) * falling(n, j) * x**(n-2-j)
                       for j in range(n-1))
        values = [evaluate(x) for x in (a, a+1, b, b+1)]
        assert 0 < a < a+1 < b
        if n == 4:
            assert values[0] == values[2] == 0
        else:
            assert all(t*s > 0 for t,s in zip(values, (1,-1,-1,1)))
        assert (b+1-a)**2*(2*n+1)*(2*n-5)*100 < 31**2*4*a*(b+1)
    print("PASS exact spacing comparisons for N=4..11 and large-N constants")


def estimator():
    # Transfer constant for the model velocity and contradiction in (1).
    assert -Q(1,15)+Q(14,15)**2/5 > Q(1,10)
    assert Q(15,16)**2/10 > Q(17,256)
    assert Q(2,3) > Q(4,9)
    rng = Random(2)
    jets = accepted = rejected = 0
    tail = [1, -2, 3]
    t = sum(map(abs, tail))
    for n in range(3,42):
        for _ in range(30):
            head = [rng.choice([-5,-3,-1,0,0,1,3,5,10,-100]) for _ in range(n-2)]
            c = [1]
            for a in head:
                c = [1]+[u+a*w for u,w in zip(c[1:]+[0], c)]
            for x in [0,1,-1,20,-9,rng.choice(range(1,6))*n,-64*n*t,64*n*t]:
                # Scaled E_l = x^l E_l, with the polynomial limit at zero.
                e = [sum(falling(l,r)*v*x**(l-r)
                         for r,v in enumerate(c[:l+1])) for l in range(n+1)]
                for l in range(1,n):
                    assert l*abs(x*x*e[l-1]) <= 16*n*max(abs(x*e[l]),abs(e[l+1]))
                    jets += 1
                # At input S_1+x the known translated polynomial and all its
                # derivatives equal the full Jensen jet at x.
                out = [falling(n,j)*e[n-j] for j in range(n+1)]
                for a in tail:
                    out = [u+a*w for u,w in zip(out,out[1:]+[0])]
                feasible = all(abs(out[j]) <= sum(t**i*abs(w)
                               for i,w in enumerate(out[j+1:],1)) for j in (0,1))
                if x == 0:
                    assert feasible
                    accepted += 1
                elif abs(x) == 64*n*t:
                    assert not feasible
                    rejected += 1
    assert (jets, accepted, rejected) == (196560,1170,2340)
    print("PASS finite derivative inequalities", jets)
    print("PASS true translations", accepted, "excluded boundaries", rejected)


if __name__ == "__main__":
    spacing()
    estimator()
