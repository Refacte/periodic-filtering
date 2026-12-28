"""Exact finite challenges for the angular sign and information bounds.
Python 3, standard library only. No physical oracle, file reads or writes.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, prod, ceil, isqrt


def psd(matrix):
    """Exact Schur complements, with the singular zero-diagonal rule."""
    while matrix:
        a = matrix[0][0]
        x = matrix[0][1:]
        if a < 0 or (a == 0 and any(x)):
            return False
        matrix = [[v - (x[i] * x[j] / a if a else 0)
                   for j, v in enumerate(row[1:])]
                  for i, row in enumerate(matrix[1:])]
    return True


def moments(a, d):
    return [sum(x*x*(1+x)**j for x in a) for j in range(2*d+1)]


def powers(M):
    # S[j] at j >= 2. Slots zero and one are unused.
    return [0, 0]+[sum((-1)**(n-j)*comb(n, j)*M[j] for j in range(n+1))
                   for n in range(len(M))]


def paired(M, d, t):
    loc = psd([[M[i+j+1]-t*M[i+j] for i in range(d)] for j in range(d)])
    feasible = psd([[M[i+j]-(1-t)**2*t**(i+j) for i in range(d+1)]
                    for j in range(d+1)])
    return loc and not feasible, feasible


def test_hankel():
    total = singular = 0
    for a in combinations_with_replacement(list(map(F, [-2, -1, F(-1, 2), 0, F(1, 2), 1])), 4):
        M = moments(a, 4)
        gap = 1+min(min(a), F(0))
        rank = len(set(a)-{F(0)})
        for t in [F(i, 4) for i in range(-6, 4)]:
            success = False
            for d in range(1, 5):
                ok, feasible = paired(M, d, t)
                assert not ok or t < gap
                assert not success or ok
                if d >= rank:
                    assert ok == (t < gap)
                    assert feasible == (t-1 in a)
                    singular += 1
                if d == 1 and M[0] <= 1 and gap > 0 and t == 0:
                    assert ok
                success = ok
                total += 1
        for d in range(1, 5):
            prev = True
            any_feasible = False
            for t in [F(i, 4) for i in range(-6, 4)]:
                ok, feasible = paired(M, d, t)
                assert not ok or (prev and not any_feasible)
                prev, any_feasible = ok, any_feasible or feasible
    M = moments([F(-2)], 2)
    assert [paired(M, 2, F(t))[1] for t in [-2, -1, 0, 1]] == [False, True, False, True]
    # No real roots is not enough for the polynomial sign test.
    # (1+x)^2 + x^2/4 takes value 1/4 at the negative entry v=-1.
    assert 4*F(1, 4)**2 < 1
    print("Threshold cases", total, "including d at least the support size", singular)


def convolution(x, y):
    out = [F(0)]*(len(x)+len(y)-1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            out[i+j] += u*v
    return out


def poly_of_roots(roots):
    p = [F(1)]
    for r in roots:
        p = convolution(p, [-r, F(1)])
    return p


def eval_poly(c, x):
    v = F(0)
    for u in reversed(c):
        v = x*v+u
    return v


def taylor(M, g):
    s = powers(M)
    c = [F(1)]
    for n in range(1, len(s)):
        c.append((g*c[-1]+sum((-1)**(j+1)*s[j]*c[n-j] for j in range(2, n+1)))/n)
    return c


def test_determinant():
    eps = F(1, 10**9)
    for a, d, R, A in [
        (list(map(F, [F(-3, 4), F(-1, 2), F(1, 2), F(1, 3)])), 18, F(4), F(2)),
        ([eps-1]*4, 10, 1/(20*eps), F(2))
    ]:
        M = moments(a, d)
        g = -M[0]
        c = taylor(M, g)
        N = 2*d+2
        assert M[0] <= A*A
        ordinary = [F(1)]
        for x in a:
            ordinary = convolution(ordinary, [F(1), x])
        expseries = [F(1)]
        for n in range(1, N+1):
            expseries.append(expseries[-1]*(g-sum(a))/n)
        assert c == convolution(ordinary, expseries)[:N+1]
        if d == 18:
            W = F(3)**ceil(M[0]*(R+R**2/2))
        else:
            J, Z = (4*M[0])//1, M[2]
            budget = 1-4*Z*R-2*Z*R**2
            assert budget > 0 and 4*M[0]*Z*R**2 < budget**2
            W = 3*(1+A*R)**J
        error = W/(R**N*(R-1))
        bmin = min(sum(c[j]*comb(k, j)/comb(N, j) for j in range(k+1))
                   for k in range(N+1))
        assert bmin > error > 0
        print("Positive Bernstein certificate, degree", N, "tail below 10^-", next(
            k for k in range(200, -1, -1) if error*10**k < 1))
    # Two equal negative v values give D(1)>0 but a double zero in the interval.
    assert (1-2)**2 > 0 and (1-2*F(1, 2))**2 == 0

def newton(c, order):
    assert c[-1] == 1
    s = [len(c)-1]
    for j in range(1, order+1):
        s.append(-j*c[-1-j]-sum(c[-1-i]*s[j-i] for i in range(1, j)))
    return s


def test_hidden_pairs():
    count = 0
    pvalues = [F(1, 2), F(1), F(11)]
    for r in range(1, 5):
        for p in pvalues:
            for d in range(1, 4):
                n = 2*d+3
                h = F(1, 8*n*(isqrt(n-1)+1)) if p < 1 else F(1, (2*n)**(int(p)+1))
                eps = F(1, 1048576**n * n**ceil(p*n/r))
                c1 = F(1, 1000)
                roots = [c1*eps]+[i*eps for i in range(2, r+1)]
                bulk = [1+i*h for i in range(1, n+1)]
                roots += bulk
                if p < 1:
                    assert sum((x-1)**2 for x in roots) < r+F(1, 2)
                else:
                    assert (n+F(1, 3))*h < F(r, n+r)**int(p)
                at_zero = prod(-v for v in roots)
                original = poly_of_roots([x-1 for x in roots])
                S = newton(original, 2*d+2)
                assert S[1:] == [sum((x-1)**j for x in roots) for j in range(1, 2*d+3)]
                assert eval_poly(original, F(-1)) == at_zero
                for multiplier in (1, 2):
                    competitor = original.copy()
                    competitor[0] -= multiplier*at_zero
                    assert newton(competitor, 2*d+2) == S
                    assert (eval_poly(competitor, F(-1)) == 0) == (multiplier == 1)
                    intervals = [(-2*c1*eps, (-F(1, 2) if multiplier == 2 else F(1, 2))*c1*eps)]
                    intervals += [((i-F(1, 4))*eps, (i+F(1, 4))*eps) for i in range(2, r+1)]
                    intervals += [(u-h/3, u+h/3) for u in bulk]
                    assert all(intervals[j][1] < intervals[j+1][0] for j in range(n+r-1))
                    for lo, hi in intervals:
                        left = prod(lo-v for v in roots)-multiplier*at_zero
                        right = prod(hi-v for v in roots)-multiplier*at_zero
                        assert left*right < 0, (r,p,d,multiplier,lo>1)
                    count += 1
    print("Exact equal-moment pairs with disjoint root brackets", count)


def test_finite_gauge():
    count = 0
    for k in (2, 3, 4):
        for p in (1, 2, 11):
            K = F(3)
            a = [(-1)**i*K/i**p for i in range(1, 13)]
            X = K/k**p
            C = 1+F(1, 2*p-1)
            q = [F(1)]
            for v in a:
                if abs(v) > X:
                    q = convolution(q, [F(1), -(X/v)**2])
            taylor_inv = [F(1)]
            for j in range(1, k+1):
                taylor_inv.append(-sum(q[i]*taylor_inv[j-i] for i in range(1, min(j+1, len(q)))))
            b = convolution(q, taylor_inv)
            f = [F(0)]*(2*len(b)-1)
            for j, c in enumerate(b):
                f[2*j] = c/X**(2*j)
            assert f[0] == 1 and len(f)-1 <= 4*k
            for j in range(41):
                x = j*X/40
                value = eval_poly(f, x)
                assert 0 <= value <= 1 and 1-value <= 4*(x/X)**2
            M = moments(a, 4*k)
            s = powers(M)
            cost = sum(v*s[i+2] for i, v in enumerate(convolution(f, f)))
            assert cost == sum((x*eval_poly(f, x))**2 for x in a) <= C*k*X**2
            g = -sum(f[j]*s[j+1] for j in range(1, len(f)))
            assert g == sum(x*(1-eval_poly(f, x)) for x in a)
            excess = abs(g-sum(a[:k]))-4*k*X/(2*p-1)
            assert excess <= 0 or excess**2 <= C*(k*X)**2
            count += 1
    print("Finite gauge checks from the exact moments", count)


def test_weighted():
    count = ties = 0
    for q in [F(1, 2), F(1, 3), F(3, 4)]:
        L, n = 12, 9
        tau = q*(1+F(1, L))
        eta = (1-tau)/4
        assert tau < 1
        weights = sorted([i*q**i for i in range(1, L+1)], reverse=True)
        gamma = q**L/32
        w = [gamma*(L+i)*q**i/3 for i in range(1, n+1)]
        bulk = [1+x for x in w]
        for r in range(1, 4):
            budget = sum(1/x**2 for x in weights[:r])+F(1, 2)
            assert budget < sum(1/x**2 for x in weights[:r+1])
            cost = sum(((1+eta)*x/((L+i)*q**(L+i)))**2 for i, x in enumerate(w, 1))
            assert cost < F(1, 2)
            target = F(1, 2**80)**n * prod(range(1, n+1)) * F(1, 3)**n * q**(n*(n+1)//2)
            eps = F(1, 2**(((1/target).__ceil__().bit_length()+r-1)//r))
            assert eps**r <= target
            c1 = F(1, 1000)
            near = [c1*eps]+[i*eps for i in range(2, r+1)]
            roots = near+bulk
            const = prod(-x for x in roots)
            c = poly_of_roots([x-1 for x in roots])
            changed = c.copy()
            changed[0] -= const
            assert newton(c, n-1) == newton(changed, n-1)
            assert eval_poly(changed, F(-1)) == 0
            intervals = [(-eps*c1, eps*c1)]
            intervals += [((i-F(1, 4))*eps, (i+F(1, 4))*eps) for i in range(2, r+1)]
            intervals.extend((1+(1-eta)*x, 1+(1+eta)*x) for x in reversed(w))
            assert all(intervals[i][1] < intervals[i+1][0] for i in range(n+r-1))
            for lo, hi in intervals:
                assert (prod(lo-x for x in roots)-const)*(prod(hi-x for x in roots)-const) < 0
            count += 1
            if r >= 2:
                # Exact threshold for r-1. Force the competing norm into r slots.
                A2 = sum(1/x**2 for x in weights[:r])
                M = moments([x-1 for x in near], 2)
                Z, M0 = M[2], M[0]
                high = 2*r**2*eps
                assert 4*Z <= high**2 < 1 and M0-4*Z > (r-1)*(1+high)**2
                assert sum(((x-1)/z)**2 for x,z in zip(near, weights)) <= A2
                ties += 1
    print("Weighted root pairs", count, "threshold concentration triggers", ties)


def test_terminal():
    # Under the contour and positive jump hypotheses of the paper.
    delta = F(1, 2**159)
    ratio = 203*2**159
    assert ratio*(delta-delta**2/2) > F(405, 2)
    # Bound log K by sqrt K and log 72 by 5. Both ratios to Y decrease.
    low = 2**4096
    assert 12*(isqrt(ratio*low)+1)+5 < low//2
    assert 2**(4096*2980) > 203*2**64
    print("Terminal constant comparisons passed under the analytic inputs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks execute.")
    test_hankel()
    test_determinant()
    test_hidden_pairs()
    test_finite_gauge()
    test_weighted()
    test_terminal()
