"""Independent integer check for the two polygonal path libraries.

Run python3 -B independent.py > independent.log with standard Python 3.12.
No search code, solver, external package or other checker is imported.
Local knot evaluations and linear interpolation are exact integers in
path-specific units. Only completed tails are rounded, once, outwards.
"""
import hashlib
import json
from fractions import Fraction
from itertools import pairwise, product
from math import ceil, floor, lcm
from pathlib import Path

GRID = 10**12
SCALE = 10**40
N = 66
CASES = [
    (1, 5813, "d67c6ce005f4fe8a25144538d4ef47198f571d260ab588759779ddcdcab231e7",
     999999999999, 2524, 38, 151),
    (10, 3821, "89e731d4cf9b47f5365d8aba020f426545485fc6dfecd0cdf4e8fc3cd68088a6",
     999999999998, 2497, 26, 167),
]


def load_library(gain, digest, total):
    file = Path(__file__).with_name(f"p.{gain}.json")
    data = file.read_bytes()
    assert hashlib.sha256(data).hexdigest() == digest
    print(file.name, "SHA-256 verified", digest)
    records = json.loads(data)
    assert len(records) == 20
    library = {}
    for weight, triples in records:
        assert type(weight) is int and weight > 0 and len(triples) == N
        assert all(len(v) == 3 and all(type(k) is int for k in v) for v in triples)
        geometry = tuple(tuple(v) for v in triples)
        library[geometry] = library.get(geometry, 0) + weight
    assert len(library) == 15 and sum(library.values()) == total
    return library


def path(triples, power, gain):
    # Physical (unscaled) values throughout the matrix and edge checks.
    q = Fraction(gain, 10000)**2
    B = 1 + power*q
    inv_pi = B/(power*q)
    x, y = B/(q*(power+B)), B/(power+B)
    assert 1 < x < inv_pi and 0 < y < 1
    assert x*(1/inv_pi+q) == 1 and y == x*q
    step_square = x*y/N**2
    nodes = []
    for k in range(N+1):
        off_square = k*k*step_square
        if k == N:
            a, c, d, s, u = x, y, 0, 0, 1
        else:
            a, c, s = (Fraction(v, GRID) for v in triples[k])
            if k == 0:
                d, u = a, c
            else:
                assert c > s and inv_pi > a
                d = Fraction(floor(GRID*(a-off_square/(c-s))), GRID)
                u = Fraction(ceil(GRID*(c+off_square/(inv_pi-a))), GRID)
                # Adjacent ticks in the tighter direction would fail.
                assert (a-d-Fraction(1, GRID))*(c-s) < off_square
                assert (inv_pi-a)*(u-c-Fraction(1, GRID)) < off_square
        assert 0 <= d <= a < inv_pi and 0 <= s <= c <= u <= 1
        assert (a-d)*(c-s) >= off_square
        assert (inv_pi-a)*(u-c) >= off_square
        assert a*c >= off_square
        nodes.append((a, c, d, s, u))

    # Each triple is a signed total mass and its two physical abscissas.
    own = [(nodes[0][0], 0, nodes[0][0]), (Fraction(-1), 0, 1)]
    cross = [(nodes[0][1], 0, nodes[0][1])]
    for (a,c,d,s,u), (aa,cc,dd,ss,uu) in pairwise(nodes):
        da, dc = aa-a, cc-c
        assert da > 0
        # Minimal nonnegative correction for the 2-by-2 edge minor.
        correction = max(Fraction(0), (step_square-da*dc)/da)
        w = dc + correction
        assert w > 0 and da*w >= step_square
        assert correction == 0 or da*w == step_square
        own.append((da, d, dd))
        cross.append((w, s, ss))
        cross.append((-correction, u, uu))
    assert sum(v for v, _, _ in own) == x-1
    assert sum(v for v, _, _ in cross) == y
    return own, cross


def local_values(terms):
    """Direct evaluation at this tail's own knots, without a slope sweep.

    With integer abscissas l,r, the exact contribution at z is
    density * min(r-l,max(0,r-z)). Taking the LCM of all denominators
    makes the numerator an integer at every tick, even between knots.
    """
    breaks = {0, GRID}
    bars = []
    for mass, a, b in terms:
        lo, hi = sorted((a*GRID, b*GRID))
        assert int(lo) == lo and int(hi) == hi and lo >= 0
        lo, hi = int(lo), int(hi)
        breaks.update((min(lo, GRID), min(hi, GRID)))
        if hi == lo:
            assert mass == 0 or hi == 0   # 0+ excludes a mass at zero
        elif mass:
            bars.append((lo, hi, mass/(hi-lo)))
    unit = lcm(*(v.denominator for _, _, v in bars))
    coeff = [(l,r,v.numerator*(unit//v.denominator)) for l,r,v in bars]
    heights = {}
    for z in sorted(breaks):
        heights[z] = sum(b*(r-l if z <= l else r-z)
                         for l,r,b in coeff if z < r)
    return unit, heights


def enclose(local, knots):
    """Exact interpolation, then floor and ceiling in units of 10^-40."""
    unit, heights = local
    lower, upper = [], []
    for (left,a), (right,b) in pairwise(heights.items()):
        slope, rem = divmod(b-a, right-left)
        assert rem == 0
        while knots[len(lower)] < right:
            z = knots[len(lower)]
            assert left <= z < right
            num = a + (z-left)*slope
            val, rem = divmod(SCALE*num, unit)
            lower.append(val)
            upper.append(val + (rem != 0))
    val, rem = divmod(SCALE*heights[GRID], unit)
    lower.append(val)
    upper.append(val + (rem != 0))
    assert len(lower) == len(upper) == len(knots)
    return lower, upper


def box(knots, a, c):
    """Exact suffix LP on already enclosed values, including both zero limits.

    Here z,v are integer ticks. Ratios z/v do not change under rescaling.
    On each piece of C, C(v)/v is monotone. For fixed z the candidates are
    v=z and later knots. The tests for each candidate are affine in z,
    so the common knots and the limits at zero suffice.
    """
    answer = min(a[0], a[0]+c[0])
    ratio = Fraction(0)
    for z, own, cross in reversed(list(zip(knots[1:], a[1:], c[1:]))):
        ratio = min(ratio, Fraction(cross, z))
        answer = min(answer, own+z*ratio)
    return Fraction(answer)


def evaluate(knots, rows, weights, bound):
    # bound=0 and bound=1 respectively give lower and upper certificates.
    profiles = [[v[bound] for v in pair] for pair in rows]
    total = sum(weights)
    a, c = ([sum(w*t for w,t in zip(weights,col))
             for col in zip(*(pair[i] for pair in profiles))] for i in range(2))
    mixed = Fraction(min(x+y for x,y in zip(a,c)), total*SCALE)
    scaled = box(knots,a,c)/(total*SCALE)
    # Each ordered pair is minimized over the common knots of both tails.
    # Above one all negative terms vanish, by the verified endpoint bounds.
    paired = {}
    for i,j in product(range(len(profiles)), repeat=2):
        ai,ci = profiles[i]
        aj,cj = profiles[j]
        value = min(min(x+y, z+w) for x,y,z,w in zip(ai,cj,aj,ci))
        paired[i,j] = Fraction(value, SCALE)
    return mixed, scaled, paired


def report(label, low, high):
    # At most two tails contribute, each bracketed within one unit.
    assert 0 <= high-low <= Fraction(2, SCALE)
    print(label, "in", [floor(low*10**18), ceil(high*10**18)], "x 10^-18")


def verify(power, gain, digest, total, count, pos, neg):
    library = load_library(gain,digest,total)
    local = [[local_values(masses) for masses in path(record,power,gain)]
             for record in library]
    knots = sorted({z for pair in local for unit, values in pair for z in values})
    assert len(knots) == count and knots[0] == 0 and knots[-1] == GRID
    rows = [[enclose(values,knots) for values in pair] for pair in local]
    weights = list(library.values())
    mlo,blo,plo = evaluate(knots,rows,weights,0)
    mhi,bhi,phi = evaluate(knots,rows,weights,1)
    assert blo > Fraction(pos,10**6) and blo <= mlo and bhi <= mhi
    assert len(plo) == len(phi) == 225
    assert all(plo[p] <= phi[p] < -Fraction(neg,1000) for p in phi)
    best = max(plo, key=plo.get)
    assert all(plo[best] > phi[p] for p in phi if p != best)
    print(f"P={power} g=0.{gain} | 20 records, 15 paths, 67 nodes, 66 edges per path")
    print("Integer weight sum",total,"| knots including 0+ and 1",len(knots))
    report("Symmetric mixed minimum", mlo, mhi)
    report("Scaled box minimum", blo, bhi)
    report("Best pure-pair minimum", max(plo.values()), max(phi.values()))
    print("Best pure pair (one-based)",tuple(i+1 for i in best))
    print(f"PASS. Scaled minimum > {pos}/10^6. All 225 pure minima < -{neg}/1000.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions before verification.")
    print("python3 -B independent.py > independent.log")
    print("Two users. Standard library. Deterministic. No solver, seed or numerical tolerance.")
    print("Exact local LCM sums and interpolation. Outward rounding of tails at 10^-40.")
    for case in CASES:
        verify(*case)
    print("PASS for both mixtures on the full scaled domains and all 450 ordered pure pairs.")
