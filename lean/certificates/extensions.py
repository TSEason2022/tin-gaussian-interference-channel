"""Independent rational checks for the weighted and two-level examples.

Run python3 -B extensions.py > extensions.log.  Only the standard library is
used. No output or code of the other checkers is read. For the Jensen bound
we differentiate M directly, including at channels off the log boundary.
The analytic shape of this bound, uniqueness at the transition, and
monotonicity of the threshold tests are established in the manuscript.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor

if not __debug__:
    raise SystemExit("Enable assertions for verification.")


def affine(c, *terms):
    """Enclose c + sum(weight * interval) with exact signed weights."""
    lo = hi = Q(c)
    for weight, (left, right) in terms:
        assert left <= right
        a, b = weight*left, weight*right
        lo += min(a, b)
        hi += max(a, b)
    return lo, hi


def small_log(x):
    """24 terms of 2 atanh(y), evaluated by Horner's rule."""
    assert 1 <= x <= 2
    y = (x-1)/(x+1)
    acc = Q(0)
    for j in range(47, 0, -2):
        acc = Q(1, j) + y*y*acc
    low = 2*y*acc
    # Replace every omitted denominator by 49 and sum the geometric series.
    return low, low + 2*y**49/(49*(1-y*y))


LOG2 = small_log(Q(2))


@lru_cache(None)
def log(x):
    """All logarithms in this implementation have arguments at least one."""
    assert isinstance(x, Q) and x >= 1
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    assert k >= 0 and 1 <= x/2**k < 2
    return affine(0, (k, LOG2), (1, small_log(x/2**k)))


def show(label, bounds, places=12):
    lo, hi = bounds
    a, b = floor(lo*10**places), ceil(hi*10**places)
    assert 0 <= b-a <= 2
    print(f"  {label} in [{a}, {b}] x 10^-{places}")


def phi(v):
    assert 0 < v < 1
    return affine(-1, (1/v, log(1/(1-v))))


def weights():
    print("Asymmetric channel, powers (3,1), both cross-gain magnitudes 1/2.")
    P = (Q(3), Q(1))
    q = Q(1, 2)**2
    B = [1+q*P[1-i] for i in range(2)]
    p = [P[i]/(P[i]+B[i]) for i in range(2)]
    pi = [q*P[i]/B[1-i] for i in range(2)]
    z = [pi[i]/p[i] for i in range(2)]
    assert z == [Q(17, 28), Q(11, 20)] and p[0] > p[1]
    for w2, expected in ((Q(1), ("0.162165", "-0.002670")),
                         (Q(12, 13), ("0.130344", "0.006232"))):
        w = (Q(1), w2)
        for i in range(2):
            j = 1-i
            assert z[i] < w[i] <= 1
            slack = affine(0, (1, phi(p[i])), (-1, phi(z[j]*p[i]/w[j])),
                           (-w[i], phi(pi[i])))
            center = Q(expected[i])
            assert max(abs(v-center) for v in slack) < Q(1, 2_000_000)
            show(f"weights (1,{w2}), row {i+1}, slack (rounded {expected[i]})", slack)


def M(m, v):
    return affine(-m, (m+v, log(1+m/v)))


def derivative(m, v):
    return affine(-m/v, (1, log(1+m/v)))


def psi(m, t):
    return affine(0, (1, M(m, t)), (-2, M(m, Q(1))))


def jensen(m, t, s):
    """Gamma and its slope at fixed m,t. No assumption that Psi vanishes."""
    B = 1+m
    q, alpha = t/B, (1-t)/B
    assert 0 < alpha < 1 and q+alpha == 1/B
    tau, v = q*(m+s), (m+s)/B
    value = affine(0, (1, M(m, tau)), (-1, M(m, v)),
                   (alpha-1, M(m, Q(1))), (-alpha, M(m, s)))
    slope = affine(0, (q, derivative(m, tau)), (-1/B, derivative(m, v)),
                   (-alpha, derivative(m, s)))
    return value, slope


def transition():
    print("Transition bracket via N=BR Gamma'(1)-t Psi, including the correction off boundary.")
    left, right = Q("1.14394143989"), Q("1.14394143990")
    for m, t, sign in ((left, Q("0.3741328815957"), -1),
                       (right, Q("0.3741328815947"), 1)):
        F = psi(m, t)
        slope = jensen(m, t, Q(1))[1]
        N = affine(0, ((1+m)*(m+t), slope), (-t, F))
        assert min(sign*v for v in F+N) > 0
        print(f"  m={m}, t={t}")
        show("Psi", F, 18)
        show("N", N, 18)
    # Psi decreases in t and N/[m^2(1-t)] increases in t. The two
    # matching signs therefore persist for N at the root in t.
    print("  Using the transition proof, 1.14394143989 < m_c < 1.14394143990.")
    return left, right


def examples():
    left, right = transition()
    for P, gain in ((1, "0.5813"), (10, "0.3821")):
        q = Q(gain)**2
        m, B = P*q, 1+P*q
        t = q*B
        assert 0 < t < 1
        inflection = m*(B+1)*(B+t)/(B*B-t)
        F = psi(m, t)
        v1, d1 = jensen(m, t, Q(1))
        assert max(F[0], v1[0]) <= min(F[1], v1[1]) < 0
        if P == 1:
            assert m == Q("0.33790969") < left and F[1] < Q("-0.000105")
            cases = (Q(1),)
        else:
            assert m == Q("1.4600041") > right and F[1] < Q("-0.01746")
            cases = (Q(6, 5), Q(3, 2))
        relation = "<" if P == 1 else ">"
        print(f"P={P}, g={gain}, m={m} {relation} m_c, t={t}")
        show("Inflection point", (inflection, inflection))
        show("Psi = Gamma(1)", F)
        show("Gamma'(1)", d1)
        for a in cases:
            assert 1 <= a < inflection
            value, slope = jensen(m, t, a)
            tangent = affine(0, (1, value), (1-a, slope))
            assert slope[1] < Q("-0.009") and tangent[1] < 0
            if a > 1:
                show(f"Gamma({a})", value)
                show(f"Gamma'({a})", slope)
                show(f"Tangent at {a} evaluated at 1", tangent)
            if a == Q(6, 5):
                # Alternative proof using the tangent at 1 on [1,6/5].
                assert v1[1] < Q("-0.01746") and 0 < d1[0] <= d1[1] < Q("0.0168")
                bound = affine(0, (1, v1), (a-1, d1))
                assert bound[1] < Q("-0.01410")
                show("Tangent at 1 evaluated at 6/5", bound)
            elif a == Q(3, 2):
                assert slope[1] < Q("-0.030") and tangent[1] < Q("-0.008")
            else:
                assert a == 1 and tangent[1] < Q("-0.000105")


def thresholds():
    """Check both half-unit endpoints of each proposed rounded result."""
    data = (
        ("0.1", "0.676189 0.683232 0.685733 0.690723"),
        ("1", "0.545121 0.569840 0.581035 0.601799"),
        ("10", "0.334117 0.361788 0.380067 0.404201"),
        ("100", "0.174623 0.192702 0.209350 0.222176"),
        ("1000", "0.085351 0.095044 0.106329 0.111100"),
        ("10000", "0.040546 0.045343 0.051829 0.053315"),
    )
    print("Gain thresholds. Signs at the rounded gain plus or minus 1/2000000.")
    print("  P   disk   prior   logarithmic   Gaussian bound  signs (left,right)")
    for power, values in data:
        P = Q(power)
        for k, gain in enumerate(values.split()):
            for sign in (-1, 1):
                g = Q(gain) + Q(sign, 2_000_000)
                q = g*g
                B, S = 1+q*P, 1+(1+q)*P
                if k == 0:
                    bounds = (1-2*(g*B)**2,)*2
                elif k == 1:
                    bounds = (1-q*B*(B+1),)*2
                elif k == 2:
                    bounds = psi(q*P, q*B)
                else:
                    # Equal-power tangent minus axis rate at T=BS-1.
                    bounds = affine((B*S-1-2*P)/(B*S), (2, log(S/B)), (-1, log(B*S)))
                assert max(sign*v for v in bounds) < 0, (power, k, gain, sign)
        print(f"  {power:>5}   {values}   (+,-) for all four")


if __name__ == "__main__":
    print("python3 -B extensions.py > extensions.log")
    print("Python standard library, deterministic Fraction arithmetic. No seed, solver or tolerance.")
    print("24 odd log terms after binary reduction. Remainder <= 2y^49/[49(1-y^2)].")
    print("Two users, two weight pairs, two transition probes, two path examples and 6 x 4 thresholds.")
    weights()
    examples()
    thresholds()
    print("PASS. Exact enclosures for four slacks, both exclusions and 24 rounded thresholds.")
