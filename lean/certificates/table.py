"""Exact enclosures for the four plotted thresholds and the weight example.

From this directory, run python3 -B table.py > table.log.  No dependencies.
For fixed P>0 all four tests are intervals in g>=0. The first two left
sides increase. For g>0 the sign of F is that of phi(P/S)-2 phi(qP/B),
strictly decreasing since phi increases. For J, -(BS)^2 times dJ/dB is
2B^3+5PB^2+3P^2B-(1+2P)(2B+P), positive at B=1 and increasing for B>=1.
Only signs at exact half-unit endpoints are needed for rounding.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import floor, ceil

if not __debug__:
    raise RuntimeError("Verification requires Python assertions")

M = 10**6
N = 24
powers = ("0.1", "1", "10", "100", "1000", "10000")
tests = ("disk", "fixed", "F", "J")


@lru_cache(None)
def reduced_log(x):
    """For rational x in [1,2], bound log x by the atanh series."""
    assert 1 <= x <= 2
    y = (x - 1) / (x + 1)
    u = 2 * sum(y**(2*k+1)/(2*k+1) for k in range(N))
    return u, u + 2*y**(2*N+1)/((2*N+1)*(1-y*y))


def log_bounds(x):
    assert x > 0
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    lo, hi = reduced_log(x)
    a, b = reduced_log(Q(2))
    return lo + min(k*a,k*b), hi + max(k*a,k*b)


def test(P, g, name):
    q = g*g
    B = 1 + q*P
    S = B + P
    if name == "F":
        l1,h1 = log_bounds(S/B)
        l2,h2 = log_bounds(B)
        return q*S*l1-2*B*h2+B-1, q*S*h1-2*B*l2+B-1
    if name == "J":
        a,b = log_bounds(S/B**3)
        delta = 1-(1+2*P)/(B*S)
        return delta+a,delta+b
    if name == "disk":
        d = 1 - 2*q*B*B
    else:
        assert name == "fixed"
        d = 1 - q*B*(B+1)
    return d,d


def bracket(P, name):
    """Return k if the root lies strictly between (k +/- 1/2) / 10^6."""
    a,b = 0,M-1
    while a < b:
        mid = (a+b)//2
        lo,hi = test(P,Q(2*mid+1,2*M),name)
        assert lo>0 or hi<0, (P, name, mid)
        if lo>0:
            a = mid+1
        else:
            b = mid
    left = test(P,Q(2*a-1,2*M),name)[0]
    right = test(P,Q(2*a+1,2*M),name)[1]
    assert 0 < a < M and left>0>right, (P,name,a)
    return a,left,right


def phi3(x):
    assert 0 < x < 1
    p = x/2 + x**2/3 + x**3/4
    return p,p+x**4/(5*(1-x))


def weight_examples():
    p = (Q(12,17),Q(4,11))
    z = (Q(17,28),Q(11,20))
    for w in ((Q(1),Q(1)),(Q(1),Q(12,13))):
        for i in range(2):
            j = 1-i
            assert z[i] < w[i] <= 1
            a,b = phi3(p[i])
            c,d = phi3(z[j]*p[i]/w[j])
            e,f = phi3(z[i]*p[i])
            lo,hi = a-d-w[i]*f,b-c-w[i]*e
            if i==1 and w[1]==1:
                assert hi < -Q(1,1000)
            else:
                assert lo > Q(1,1000)
            print("(r_1,r_2)=(1,%s) row %d slack in [%d,%d] x 10^-9" %
                  (w[1],i+1,floor(lo*10**9),ceil(hi*10**9)))


if __name__ == "__main__":
    print("python3 -B table.py > table.log")
    print("Two users, six powers, four scalar thresholds per power, two endpoint signs per threshold.")
    print("Deterministic integer bisection. No solver, seed or floating tolerance.")
    print("Exact fractions. Log series terms",N,"with a geometric remainder bound.")
    print("All gains rounded to nearest 10^-6. Signs checked at +/- 1/2,000,000.")
    print("%7s %10s %10s %10s %10s" % (("P",)+tests))
    certs = []
    for P in powers:
        row = []
        for name in tests:
            k,lo,hi = bracket(Q(P),name)
            row.append("0.%06d"%k)
            certs.append((P,name,lo,hi))
        print("%7s %10s %10s %10s %10s" % ((P,)+tuple(row)))
    print("Left lower and right upper bounds on each slack, units 10^-18")
    for P,name,lo,hi in certs:
        a,b = floor(lo*10**18),ceil(hi*10**18)
        assert a>0>b
        print("%7s %8s %19d %19d"%(P,name,a,b))
    for P,g,sign in (("100","0.2",1),("1","0.5813",-1),("10","0.3821",-1)):
        lo,hi = test(Q(P),Q(g),"F")
        assert min(sign*lo,sign*hi)>0
        print("F at P=%s g=%s in [%d,%d] x 10^-12" % (P,g,floor(lo*10**12),ceil(hi*10**12)))
    print("Asymmetric weights, three terms of the phi series and a geometric remainder")
    weight_examples()
    print("PASS")
