"""Rational sign certificates for four symmetric Gaussian interference channels.

Replay from this directory: python3 -B twolevel.py > twolevel.log
Only the Python standard library is used. No floating-point operations.
The signs certify the scalar tests, conditional on the receiver inequality.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor, isqrt

POINTS = ((100, "0.20970"), (1000, "0.10655"),
          (10000, "0.05192"), (1230, "0.1"))
SCALE = 10**30
TERMS = 32
DISPLAY = 10**15


class Interval:
    """Closed rational interval. All divisions below have positive denominators."""
    def __init__(self, a, b=None):
        self.lo = Q(a)
        self.hi = self.lo if b is None else Q(b)
        assert self.lo <= self.hi

    def __add__(self, other):
        y = interval(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        y = interval(other)
        ends = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = interval(other)
        assert y.lo > 0
        return self * Interval(1/y.hi, 1/y.lo)

    def __rtruediv__(self, other):
        return interval(other) / self


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def sqrt_positive(g):
    # floor(sqrt(floor(g D^2))) = floor(D sqrt(g)).
    a = isqrt(floor(g*SCALE*SCALE))
    assert a*a <= g*SCALE*SCALE < (a+1)**2
    return Interval(Q(a, SCALE), Q(a+1, SCALE))


@lru_cache(None)
def log_unit(x):
    # For 1 <= x <= 2, z=(x-1)/(x+1) is in [0,1/3].
    # After TERMS positive terms of 2 atanh(z), bound the remaining
    # denominators below by 2*TERMS+1 and sum the geometric series.
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    a = sum(2*z**(2*j+1)/(2*j+1) for j in range(TERMS))
    err = 2*z**(2*TERMS+1)/((2*TERMS+1)*(1-z*z))
    return Interval(Q(floor(SCALE*a), SCALE), Q(ceil(SCALE*(a+err)), SCALE))


def log_point(x):
    x = Q(x)
    assert x > 0
    k = 0
    while x >= 2:
        k += 1
        x /= 2
    while x < 1:
        k -= 1
        x *= 2
    return log_unit(x) + k*log_unit(Q(2))


def log(x):
    y = interval(x)
    return Interval(log_point(y.lo).lo, log_point(y.hi).hi)


def check_same(a, b):
    # Retain the wider hull so the sign holds for both evaluations.
    assert max(a.lo, b.lo) <= min(a.hi, b.hi)
    return Interval(min(a.lo, b.lo), max(a.hi, b.hi))


def show(label, y):
    print(f"  {label:18s} [{floor(DISPLAY*y.lo)}, {ceil(DISPLAY*y.hi)}] x 10^-15")


def verify(P, text):
    g = Q(text)
    q = g*g
    m = q*P
    B = 1+m
    S = P+B
    R = q*S
    root = sqrt_positive(g)
    s = Q(13, 20)/root
    L2 = g*root
    L1 = (B/R-1)*(1-L2)   # equality in the coefficient constraint
    tau_s = q*(m+s)
    Rs = m+tau_s
    assert P > 0 and 0 < q*B < 1 and s.lo >= 1
    assert 0 < tau_s.lo <= tau_s.hi < 1 and 0 < L2.lo <= L2.hi < 1 and L1.lo > 0
    print(f"P={P}, g={text}  domain PASS")
    show("s", s)
    show("L_1", L1)
    show("L_2", L2)

    # F = qP [phi(P/S) - 2 phi(m/B)] is the symmetric logarithmic margin.
    def phi(u):
        assert 0 < u < 1
        return -log(1-u)/u-1

    normalized = phi(P/S)-2*phi(m/B)
    F = check_same(R*log(S/B)-2*B*log(B)+m, m*normalized)
    assert normalized.hi < 0 and F.hi < 0
    show("F/(qP)", normalized)
    show("F", F)
    for label, theta, coeff in (("delta_1", Interval(1), L1),
                                 ("delta_2", s, L2)):
        # Bound delta_ell using both H_m(tau_s,k) and its logarithmic expansion.
        k = coeff*(m+s)/Rs
        assert k.lo > 0 and theta.lo > tau_s.hi
        rhs = ((m+theta)*log(1+m/theta)-m)/Rs
        h = log(Rs)+k*log(tau_s)-(1+k)*log((1+k)/(1/Rs+k/tau_s))
        compact = log(1+coeff/q)+k*log(k+tau_s/Rs)-(1+k)*log(1+k)
        delta = check_same(h-rhs, compact-rhs)
        assert delta.lo > 0
        show(label, delta)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled. Omit -O and -OO.")
    print("Command: python3 -B twolevel.py > twolevel.log")
    print("Dimensions: 4 symmetric channels, 2 users, 2 scalar noise levels per channel")
    print("Seed: none. Solver: none. Tolerance: none. Exact rational intervals.")
    print(f"sqrt and log grid 10^-30, log terms {TERMS}, outward display at 10^-15")
    print("s = 13/(20 sqrt(g)), L_2 = g sqrt(g), g = |h|")
    for power, gain in POINTS:
        verify(power, gain)
    print("PASS: both two-level margins strictly positive and F/(qP), F strictly negative at all 4 points.")
