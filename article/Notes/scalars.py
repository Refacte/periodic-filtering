"""Constant checks for the logarithmic pair estimate. Requires python-flint."""
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")


def check(bits):
    ctx.prec = bits
    def a(s):
        return arb(str(s))

    Q = 1 / a(2400)
    S = Q.sqrt()
    L = a(2400).log()
    # L^k exp(-L/2) decreases for L>2k.
    assert a("7.78") < L < a("7.784")
    assert S < a(".02042") and L*S < a(".159")
    assert L**2*S < a("1.24") and L**3*Q < a(".197")
    assert 1/(1-(1+L)*Q) < a("1.01")
    # Coefficients for lambda^2 e^(lambda/2) <= 3(e^lambda-1-lambda).
    # Beyond n=2 the right side grows at least as fast.
    for n in range(3):
        assert (n+1)*(n+2) <= 3*2**n
    assert 1 + 3*S/2 < a("1.04")
    assert a(".312")**2 + 16*Q + a(".000685") < a(".33")**2
    assert 1-2*(-a(".335")*L).exp() > a(".85")

    # t <= .72 sqrt(q_prev), using a crude curvature maximum.
    k = a(".72")
    assert a(3).sqrt()*S < a(".036")
    T = a(".041")
    assert L**2*(-L*T).exp() > 11
    assert 1-(a("6.5")+2*Q)*T+a("5.5")*T**2-(-L*T).exp() > 0
    LS = a(".159")
    A = (3/k+k)/2
    assert (LS*A).exp()*a("1.01")*a("1.24")*((3/k)**2-k**2)/8 < a("5.5")*k
    t = a(".015")
    assert k*S < t
    assert 1-(1-t)*(-k*LS).exp() < a(".13")
    # Right-root and multiplier estimates.
    assert a(".312")*a(".688")**2 > a(".312")*a(".13")+2*Q
    assert a("1.04")*Q/(a(".688")**2-a(".13")) < a(".002")
    assert a("1.04")/(a(".998")**2-a(".13")) < a("1.21")
    e = a(".001")
    assert a("1.21")*Q < e
    assert k**2+2*a("1.21")+6**4*Q**3 < 3
    assert k**2+2*a("1.21")+a("1.21")**4*Q**3 < 3

    # La<.8 in the two-root branch.
    assert 1-3*LS**2/a(".8")**2 > a(".93")**2
    assert 3*a(".197")/(a("1.93")*a(".8")*2*(1-t)) < a(".297")
    assert a(".93")*a(".8")**2/2>a(".297") and a(".8")+a(".8")/L<1
    # Centroid comparison on the second cell, z=L(1-e-t).
    assert L*(1-e-t) > 7
    assert a(7).exp() > 1+7+7*(7+1)
    # dgamma/dalpha <= t/(1-t)+Le/(1-t)^2.
    assert 2/(1-t) < a("2.04")
    assert e*t/(1-t) < a(".001")
    # Small e^2 and large e^2 branches, respectively.
    assert a(".001")+(2*k+a(".1"))*LS/(1-t)**2 < a(".26")
    assert a("2.04")*k**2+a(".26")*a(".84") < a(".6")*(k**2+a("1.99")*a(".84"))
    assert 100*k**2*e**3 < a(".001")
    assert a("2.04")*a(".001")+a(".001")+4*LS/(1-t)**2 < a(".34")*a("1.99")

    # Free-branch lower bound, including negative central height.
    # For L>=32 the bounds L^j exp(-L/2) decrease for j=1,2.
    assert 32**2*a(3).sqrt()*a(-16).exp() < a(".0011")
    assert 32**2*e**2 < a(".0011")
    assert a(".0011")/L < a(".001")
    assert a("1.01")*a(".0011")*a(".001").exp() < a(".002")
    assert a(".85")*(1-e)/a("1.002") > a(".84")
    assert (2-e)*a(".84") > a("1.67")
    # Active branch: theta_2 <= e_2^4, W_2>=e_2.
    # (1+2/e_2) theta_2 / W_2 <= (2+e_2)e_2^2.
    assert 2+e < 3
    assert (2+e)*e**2 < a(".000003")
    assert (3/a("1.67")).log()+a(".000003") < a(".6")
    print("PASS", bits, "bits, pair growth, contraction, initial diameter")


if __name__ == "__main__":
    for precision in (160, 288):
        check(precision)
