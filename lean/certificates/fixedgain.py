"""Enclose the transition in interference power, squared gain, gain and power.

The proof supplies uniqueness of the sign change of N on Psi=0 and
the signs of Psi(m,q(1+m)) on either side of m=q P_log(sqrt(q)).
This script checks the scalar inequalities used to bracket the transition.
"""
from fractions import Fraction as Q
from math import ceil, floor

if not __debug__:
    raise RuntimeError("Enable assertions for this verification.")


def log_bounds(x, n):
    """Sum n terms of 2 atanh(y), with a geometric upper bound on the tail."""
    assert isinstance(x, Q) and x > 1
    y = (x-1)/(x+1)
    lo = 2*sum(y**k/k for k in range(1, 2*n, 2))
    k = 2*n+1
    return lo, lo + 2*y**k/(k*(1-y*y))


def residuals(m, t, n):
    assert m > 0 and 0 < t < 1
    B, R = 1+m, m+t
    b = log_bounds(B, n)
    r = log_bounds(R/t, n)
    psi = tuple(R*r[i]-2*B*b[1-i]+m for i in (0, 1))
    # N is affine in log B. These bounds also imply U is increasing in t.
    assert B*b[0] > m > b[1]
    N = sorted((1-t)*m*(m-2*z)+t*m*z-t*t*(m-z) for z in b)
    return psi, N


def check(name, bounds, cutoff):
    lo, hi = bounds
    assert lo <= hi
    print(f"  {name} in [{floor(lo*10**18)}, {ceil(hi*10**18)}] x 10^-18")
    assert (hi < cutoff < 0) if cutoff < 0 else (lo > cutoff > 0)


def bracket(n, ms, ts, cuts, qs, labels):
    print(f"{n} log terms, omitted tail at most 2*y^k/(k*(1-y^2)), k={2*n+1}.")
    assert 0 < Q(ms[0]) < Q(ms[1]) and 0 < qs[0] < qs[1] < Q(1, 2)
    for i in (0, 1):
        print(f"m={ms[i]}, t={ts[i]}")
        psi, N = residuals(Q(ms[i]), Q(ts[i]), n)
        check("Psi", psi, Q(cuts[i][0]))
        check("N", N, Q(cuts[i][1]))
    # Psi decreases and U=N/[m^2(1-t)] increases in t. The signs at the
    # two probes thus give the same strict signs of N on the boundary.
    print(f"{ms[0]} < m_c < {ms[1]}")
    # Cross the endpoints. At q_low, positivity even at m_high puts m_c
    # below the positive root in m, and conversely for q_high.
    for i in (0, 1):
        m = Q(ms[1-i])
        print(f"m={ms[1-i]}, {labels[i]}, t=q(1+m)")
        psi, _ = residuals(m, qs[i]*(1+m), n)
        check("Psi", psi, Q(cuts[i][2]))


def main():
    print("python3 -B fixedgain.py > fixedgain.log")
    print("Eight scalar probes. Deterministic exact fractions, no seed, solver or tolerance.")
    print("Using uniqueness and monotonicity from the manuscript.")
    gains = ("0.417739", "0.417741")
    bracket(20, ("1.14394", "1.14395"), ("0.374133", "0.374132"),
            (("-1e-8", "-1e-8", "6e-7"), ("1e-7", "1e-7", "-1e-6")),
            tuple(Q(g)**2 for g in gains), tuple("g="+g for g in gains))
    print(f"{gains[0]} < g_c < {gains[1]}")
    m = ("1.14394143989", "1.14394143990")
    q = ("0.174507043257", "0.174507043260")
    bracket(35, m, ("0.3741328815957", "0.3741328815947"),
            (("-9.8e-14", "-2.7e-13", "2.956e-12"),
             ("3.1e-13", "8.9e-13", "-3.5628e-12")),
            tuple(map(Q, q)), tuple("q="+v for v in q))
    assert Q("0.41774040175")**2 < Q(q[0]) < Q(q[1]) < Q("0.41774040176")**2
    assert Q("6.55527375") < Q(m[0])/Q(q[1]) < Q(m[1])/Q(q[0]) < Q("6.55527376")
    print(f"{q[0]} < q_c < {q[1]}")
    print("0.41774040175 < g_c < 0.41774040176")
    print("6.55527375 < m_c/q_c < 6.55527376")
    print("PASS. All strict sign and endpoint comparisons hold.")


if __name__ == "__main__":
    main()
