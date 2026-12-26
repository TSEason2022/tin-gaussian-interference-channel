"""Exclude every choice of the two parameters in the two-level test.

Run 'python3 -B separation.py' with standard Python 3.  Gamma denotes the
Jensen upper bound of Appendix B. Its second derivative has the sign of
s-s0, and Gamma'(s) tends to zero. It suffices to find a point a=s_*
in [1,s0) with Gamma'(a)<0 and Gamma(a)+(1-a)Gamma'(a)<0.
On [1,a] the tangent at a is an upper bound, largest at 1.  From a to
s0 the derivative decreases and thereafter it increases to zero.  Thus
Gamma(s) < 0 for all s >= 1, precluding two nonnegative margins.
"""
from fractions import Fraction as Q
from math import ceil, floor

if not __debug__:
    raise RuntimeError("Enable assertions for this verification.")

TERMS = 24


def unit_log(x):
    """Enclose ln(x) on [1,2] by the series for twice atanh(y)."""
    assert isinstance(x, Q) and 1 <= x <= 2
    y = (x-1)/(x+1)
    lo = 2*sum(y**(2*j+1)/(2*j+1) for j in range(TERMS))
    # Replace all omitted denominators by the first, then sum the tail.
    k = 2*TERMS+1
    return lo, lo + 2*y**k/(k*(1-y*y))


def log_bounds(x):
    """Enclose ln(x) for every positive rational, including x < 1."""
    assert isinstance(x, Q) and x > 0
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    lo, hi = unit_log(x)
    u, v = unit_log(Q(2))
    return lo + min(k*u, k*v), hi + max(k*u, k*v)


def jensen(m, t, s):
    """Bounds on the Jensen expression and its derivative at fixed m,t.

    The simplification using Psi=0 does not apply at the two test points.
    """
    B, R = 1+m, m+t
    Rs, b = m+t*(m+s)/B, m+(m+s)/B
    u, v = log_bounds(Rs/t), log_bounds(s/B)
    w, z = log_bounds(b), log_bounds(B)
    value = tuple(Rs*u[i] + (1-t)*(m+s)/B*v[i] - b*w[1-i] - R*z[1-i] + m
                  for i in (0, 1))
    slope = tuple((t*u[i] + (1-t)*v[i] - w[1-i] + (1-t)*m/s)/B
                  for i in (0, 1))
    return value, slope


def show(name, interval):
    lo, hi = interval
    assert lo <= hi
    print(f"  {name} in [{floor(lo*10**12)}, {ceil(hi*10**12)}] x 10^-12")


def verify(P, gain, a):
    q = Q(gain)**2
    m = q*P
    B, t = 1+m, q*(1+m)
    assert m > 0 and 0 < t < 1
    s0 = m*(B+1)*(B+t)/(B*B-t)
    assert 1 <= a < s0
    value, slope = jensen(m, t, a)
    tangent = value[0]-(a-1)*slope[1], value[1]-(a-1)*slope[0]
    assert slope[1] < 0 and tangent[1] < 0
    print(f"P={P}, g={gain}, s_*={a}")
    show("inflection point", (s0, s0))
    show("Gamma(s_*)", value)
    show("Gamma'(s_*)", slope)
    show("Tangent at s_* evaluated at 1", tangent)
    if P == 1:
        assert value[1] < -Q("0.0001") and slope[1] < -Q("0.009")
    else:
        assert s0 > Q(5, 2) and value[1] < -Q("0.0235")
        assert -Q("0.031") < slope[0] <= slope[1] < -Q("0.030")
        assert tangent[1] < -Q("0.008")
        # Alternatively, use the tangent at 1 up to a, then the slope at a.
        v1, d1 = jensen(m, t, Q(1))
        assert v1[1] < -Q("0.017") and d1[1] < Q("0.017")
        show("Gamma(1)", v1)
        show("Gamma'(1)", d1)


if __name__ == "__main__":
    print("python3 -B separation.py")
    print("Two symmetric channels. Exact fractions, no seed, solver or tolerance.")
    print(f"{TERMS} log terms on [1,2] with a rational geometric remainder.")
    verify(1, "0.5813", Q(1))
    verify(10, "0.3821", Q(3, 2))
    print("PASS. Both channels fail the two-level test for every admissible s and L_2.")
