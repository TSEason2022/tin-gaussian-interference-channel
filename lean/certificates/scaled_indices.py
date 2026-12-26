"""Exact regression test for the unequal-channel rescaling in the matrix appendix.

Run python3 -B scaled_indices.py > scaled_indices.log. Reconstruct the supplied paths,
then compare direct physical column tails with their rescaled corner expressions
at four strengths. These examples check indexing. The full-box proof and the
all-knot verifiers separately establish the continuum inequalities.
"""
import json
from fractions import Fraction as Q
from itertools import pairwise, product
from math import ceil, floor
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")
D, N = 10**12, 66
samples = Q(1, 16), Q(1, 6), Q(1, 2), Q(1)


def vertices(triples, pi, x, y):
    assert len(triples) == N
    for k, triple in enumerate(triples):
        a, c, s = (Q(n, D) for n in triple)
        b2 = x*y*Q(k, N)**2
        d = Q(floor(D*(a-b2/(c-s))), D) if k else a
        u = Q(ceil(D*(c+b2/(1/pi-a))), D) if k else c
        yield a, c, d, s, u
    yield x, y, Q(0), Q(0), Q(1)


def rows(nodes, pi, step2):
    # A signed term (mass, left, right) uses affine traversal in either direction.
    a, c = nodes[0][:2]
    own, cross = [(a, 0, a), (Q(-1), 0, 1)], [(c, 0, c)]
    for k, (a, c, d, s, u) in enumerate(nodes):
        assert 0 <= d <= a < 1/pi and 0 <= s <= c <= u <= 1
        assert min((a-d)*(c-s), (1/pi-a)*(u-c)) >= k*k*step2
    for (a,c,d,s,u), (aa,cc,dd,ss,uu) in pairwise(nodes):
        da, dc = aa-a, cc-c
        assert da > 0
        W = max(dc, step2/da)
        K = W-dc
        assert K >= 0 and da*W >= step2
        own.append((da, d, dd))
        cross.extend([(W, s, ss), (-K, u, uu)])
    return own, cross


def tail(terms, eta, unit=Q(1)):
    # f'(xi)=unit*D'(unit*xi) rescales both signed mass and abscissa.
    value = Q(0)
    for mass, a, b in terms:
        l, r = sorted((unit*a, unit*b))
        if eta <= r:
            value += unit*mass*(1 if eta <= l else (r-eta)/(r-l))
    return value


def check(P0, digits):
    g = Q(digits, 10000)
    rho0 = g*g
    pi0 = P0*rho0/(1+P0*rho0)
    x0 = 1/(pi0+rho0)
    y0 = rho0*x0
    P, gain = (Q(P0, 2), Q(P0)), (g/2, g/3)  # gain indexed by transmitter
    q = [v*v for v in gain]
    B = [1+q[1-i]*P[1-i] for i in range(2)]
    pi = [q[i]*P[i]/B[1-i] for i in range(2)]
    kappa = [q[i]*B[i]/(B[1-i]*rho0) for i in range(2)]
    assert pi[0] != pi[1] and kappa[1] < Q(1, 6) < kappa[0]
    library = {}
    for w, triples in json.loads(Path(__file__).with_name(f'p.{digits}.json').read_bytes()):
        nodes = tuple(vertices(triples, pi0, x0, y0))
        library[nodes] = library.get(nodes, 0)+w
    assert len(library) == 15
    step0 = x0*y0/N**2
    corner = [rows(nodes, pi0, step0) for nodes in library]
    scaled = [[], []]
    print(f'P0={P0}, g0={g}, powers={P[0]},{P[1]}, outgoing magnitudes={gain[0]},{gain[1]}')
    for i, j in ((0, 1), (1, 0)):
        S = P[i]+B[i]
        x, y = P[i]/(S*pi[i]), B[i]/S
        ratio, r = x0/x, kappa[i]
        assert 0 < pi[i] < pi0 and 0 < r < 1 and 0 < ratio < 1
        assert x*(pi[i]+r*rho0) == 1 and x*pi[i]+y*pi[j] == 1-1/S
        assert S*x*q[i]/B[j] == 1 and S*y*q[j]/B[i] == q[j]
        # At a_N=x_i the path reaches the channel output. Check the one-edge coefficient.
        assert (1/pi[i]-x)*(1-y) == x*y and x > 1
        t = q[i]*B[i]
        assert x*y/(x-1)-y == t/(1-t)
        # On a rescaled corner path, a_N=x_* and c_N=kappa_i y_*.
        # Thus (Delta b_k)^2 = a_N c_N/N^2 = kappa_i x_* y_*/N^2.
        assert (ratio*x, ratio*y) == (x0, r*y0)
        step2 = ratio**2*x*y/N**2
        assert step2 == r*step0
        # Moving the sign of h_ij from the second input to the off-diagonal
        # gives the same observation. Divide this signed coefficient by
        # x_i sqrt(B_i/B_j) for an exact rational check. The path itself
        # uses b_k >= 0, and the tail weights depend on (Delta b_k)^2.
        for signs in product((-1, 1), repeat=2):
            # The sign is incoming, whereas the magnitude in sqrt(rho_i) is outgoing.
            h = [sgn*v for sgn, v in zip(signs, gain)]
            signed = ratio*(h[j]/abs(h[j]))*abs(h[i])
            assert signed == signs[j]*x0*gain[i]/x
            assert (signed*x/N)**2*B[i]/B[j] == step2
        for nodes, (A, C) in zip(library, corner):
            mapped = [(a,r*c,d,r*s,r*u) for a,c,d,s,u in nodes]
            assert mapped[-1][:2] == (ratio*x, ratio*y)
            Ai, Ci = rows(mapped, pi[i], step2)
            assert Ai == A and Ci == [(r*w,r*l,r*h) for w,l,h in C]
            scaled[i].append((Ai, Ci))
        print(f'  Rx-{i+1}: a_N/x_i={ratio}, kappa={r}, pi={pi[i]}')
    for i, j in ((0, 1), (1, 0)):
        for xi in samples:
            eta = pi[i]*xi
            direct = expected = wrong = Q(0)
            for w, (A,C), (Ai,_), (_,Cj) in zip(library.values(), corner, scaled[i], scaled[j]):
                direct += w*(tail(Ai, eta, pi[i])+tail(Cj, eta, pi[i]))
                expected += w*(tail(A, xi)+kappa[j]*tail(C, xi/kappa[j]))
                wrong += w*(tail(A, xi)+kappa[i]*tail(C, xi/kappa[i]))
            assert direct == pi[i]*expected and direct > 0
            if xi == Q(1, 6):
                assert expected != wrong  # this threshold detects an i/j swap
            print(f'  Tx-{i+1}: xi={xi}, floor(10^12 T_i(pi_i xi)/pi_i)={floor(D*expected/sum(library.values()))}')


if __name__ == '__main__':
    print("python3 -B scaled_indices.py > scaled_indices.log")
    print("Exact fractions. Two users, both receiver orders, four gain sign pairs per corner.")
    print("15 paths x 66 edges per corner. Deterministic. No seed, solver or tolerance.")
    for case in ((1, 5813), (10, 3821)):
        check(*case)
    print("PASS. Sampled index and scaling identities only. Full-domain checks are separate.")
