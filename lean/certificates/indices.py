"""Exact regression probes for the two-user index conventions.

Run python3 -B indices.py > indices.log. Only the standard library is used.
These finite algebra checks do not establish any entropy inequality.
The gain inputs below are in transmitter order (|h21|, |h12|).
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions to run the checks.")

CASES = (
    ("3", "1", "1/2", "1/2"),         # unequal powers in the text
    ("7/3", "2/5", "1/4", "2/7"),
    ("1/2", "9/2", "3/8", "1/5"),
    ("48", "54", "1/4", "1/3"),      # u1^2 > 3, u2^2 > 1, t1+t2 < 1
    ("4", "32", "1/2", "1/4"),       # one zero chord excess
    ("3", "48", "1/2", "1/4"),       # t1 = 1
    ("13/5", "19", "3/5", "2/5"),   # t1 > 1
)
ORDERS = ((0, 1), (1, 0))


def check(P, h, mutation=None):
    # Rows index receivers, columns index transmitters. Keep the unswapped
    # physical channel as an independent reference for all sign and power tests.
    q = [h[j][i]**2 for i, j in ORDERS]
    B = [1+h[i][j]**2*P[j] for i, j in ORDERS]
    if mutation == "q":
        q.reverse()
    if mutation == "B":
        B.reverse()
    S = [P[i]+B[i] for i in range(2)]
    u = [abs(h[j][i])*B[i] for i, j in ORDERS]
    t = [q[i]*B[i] for i in range(2)]
    pi = [q[i]*P[i]/B[j] for i, j in ORDERS]
    # Differentiate exp(2 R_TIN(P)) = S1 S2 / (B1 B2) in each input power.
    # Taking the logarithmic derivative gives d = 2 grad R_TIN(P).
    eG = S[0]*S[1]/(B[0]*B[1])
    assert eG == 1+sum(P)+(1-sum(t))*P[0]*P[1]/(B[0]*B[1])
    d = []
    for k, l in ORDERS:
        deriv_Sprod = S[l]+S[k]*h[l][k]**2
        deriv_Bprod = B[k]*h[l][k]**2
        d.append((deriv_Sprod-eG*deriv_Bprod)/(B[0]*B[1]*eG))
        assert d[k] == 1/S[k]-q[k]*P[l]/(B[l]*S[l])
    dot = sum(d[k]*P[k] for k in range(2))
    out = []
    for i, j in ORDERS:
        m = q[i]*P[i]
        R = m+t[i]
        p = P[i]/S[i]
        rho = q[i]*B[i]/B[j]
        z = pi[i]+rho
        x,y = 1/z,rho/z
        assert q[i] == h[j][i]**2 and B[i] == 1+h[i][j]**2*P[j]
        assert S[i] == 1+sum(h[i][k]**2*P[k] for k in range(2))
        assert m == B[j]-1 and t[i] == u[i]**2/B[i] and R == q[i]*S[i]
        assert z == q[i]*S[i]/B[j] == pi[i]/p and p == m/R
        assert pi[i] == 1-1/B[j] == m/(1+m) and rho == t[i]/(1+m)
        assert (z < 1) == (t[i] < 1) == (x > 1)
        assert (z == 1) == (t[i] == 1) == (x == 1)
        # Two inverses, first from the reduced pair and disturbance powers,
        # then from the local observation coordinates.
        assert q[i] == u[i]**2/B[i]**2 and P[i] == (B[j]-1)/q[i]
        assert q[i] == z*(1-p)*(1-pi[j])/(1-pi[i])
        assert P[i] == p/((1-p)*(1-pi[j]))
        assert x == B[j]/(q[i]*S[i]) and y == B[i]/S[i] == 1-p

        # At a_N=x_i, M_N=vv^T with v=(sqrt(x),sqrt(y)).
        # The second input block carries the sign of h_ij. Verify its
        # magnitude and sign separately to keep the arithmetic rational.
        incoming_sign = 1 if h[i][j] > 0 else -1
        assert S[i]*x*q[i]/B[j] == 1
        assert S[i]*y*q[j]/B[i] == h[i][j]**2 and incoming_sign*abs(h[i][j]) == h[i][j]
        assert pi[i]*x+pi[j]*y == 1-1/S[i]  # v^T Pi v
        b2 = x*y
        det = (1-pi[i]*x)*(1-pi[j]*y)-pi[i]*pi[j]*b2
        assert det == 1/S[i] > 0             # det(I-M Pi)
        assert (1/pi[i]-x)*(1-y)-b2 == 0   # upper diagonal majorant
        assert 0 < x < 1/pi[i] and 0 < y < 1
        if t[i] < 1:
            W = max(y,b2/(x-1))
            K = W-y
            assert (x-1)*W-b2 == 0 and K == y/(x-1) == t[i]/(1-t[i])
            assert 0 < d[i] < 1
        if t[i] < 1 and t[j] < 1:
            excess = x-1-t[j]/(1-t[j])
            assert excess == (1-t[i]-q[j]*B[j]**2)/(R*(1-t[j]))
            assert (excess >= 0) == (u[i]**2/B[i]+u[j]**2 <= 1)
        else:
            excess = None

        # Supporting plane on the j-axis. The algebraic identities also hold
        # outside the range where a positive slope is assumed.
        pi_i = 1-1/B[j]
        assert pi_i == pi[i]
        assert 1-d[j]-dot == pi_i-P[i]*(1-q[j])/(B[i]*S[i])
        assert eG*d[j] == 1-pi_i+pi_i*(1-t[j])/u[i]**2
        if sum(t) <= 1:
            assert 1-d[j]-dot < pi_i
            Qj = 1/d[j]-1
            assert Qj > 0 and 1/(1+Qj) == d[j]
            if u[i]**2 >= 3 and u[j]**2 >= 1:
                assert t[j] >= 1-pi_i and eG*d[j] <= 1-pi_i+pi_i**2/3
        out.append((p,z,t[i],excess))
    return tuple(out)


def main():
    print("python3 -B indices.py > indices.log")
    print("Exact Fraction arithmetic. Deterministic. No seed, solver or tolerance.")
    print("Two users, 2x2 matrices, %d cases, four sign pairs, both receiver orders." % len(CASES))
    signs = tuple(product((-1,1), repeat=2))
    detected = {"q":0, "B":0}
    excess_signs = set()
    for r, row in enumerate(CASES,1):
        a,b,g1,g2 = map(Q,row)
        P = (a,b)
        for s1,s2 in signs:
            h = ((Q(1),s2*g2),(s1*g1,Q(1)))
            result = check(P,h)
            for name in detected:
                try:
                    check(P,h,mutation=name)
                except AssertionError:
                    detected[name] += 1
                else:
                    assert name=="q" and g1==g2 or name=="B" and g1*g1*a==g2*g2*b
            if (s1,s2)==(-1,-1):
                reference = result
            else:
                assert result==reference
        if r==1:
            assert tuple(v[:2] for v in result) == ((Q(12,17),Q(17,28)),(Q(4,11),Q(11,20)))
        print("P=(%s,%s) |h21|=%s |h12|=%s" % row)
        for i,(p,z,t,excess) in enumerate(result,1):
            if excess is not None:
                excess_signs.add((excess>0)-(excess<0))
            print("  Rx-%d p=%s z=%s t=%s chord excess=%s" %
                  (i,p,z,t,"outside domain" if excess is None else excess))
    assert excess_signs == {-1,0,1}
    for name,count in detected.items():
        assert count > 0
        print("Deliberate swap of %s detected in %d signed channels." % (name,count))
    print("PASS for %d ordered signed channel probes." % (len(CASES)*len(signs)*len(ORDERS)))


if __name__ == "__main__":
    main()
