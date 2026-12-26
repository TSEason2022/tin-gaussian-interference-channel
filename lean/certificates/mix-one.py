"""Two-user symmetric witness. Integer enclosures for all knots and all pure pairings.
Run python3 -B mix-one.py next to p.5813.json. Only the standard library is needed.
"""
from fractions import Fraction as Q
from math import floor,ceil
from pathlib import Path
from collections import defaultdict
import json
if not __debug__: raise SystemExit('Enable Python assertions before verification.')
print('python3 -B mix-one.py | 2 users | deterministic | no seed, solver or floating tolerance')
print('Integer abscissa unit 10^-12, slope unit 10^-36 per tick. All comparisons are exact.')
D=10**12
UNIT=10**36
P=1
g=Q(5813,10000)
q=g*g
pi=P*q/(1+P*q)
L=1/pi
x=1/(pi+q)
y=q*x
assert 0<pi<1 and 0<q and 1<x<L and y+x*y/(L-x)==1
paths=json.loads(Path(__file__).with_name('p.5813.json').read_text())
N=66
assert len(paths)==20 and all(len(row)==N and w>0 for w,row in paths)
# Compress duplicate geometries exactly. Do not discard their mass.
unique={}
for w,pts in paths:
    key=tuple(map(tuple,pts))
    unique[key]=unique.get(key,0)+w
paths=[(w,pts) for pts,w in unique.items()]
weights=[w for w,_ in paths]
assert len(paths)==15 and sum(weights)==999999999999
print("20 weighted entries, 15 distinct paths after exact aggregation.")

def polygon(pts):
    a,c,s=pts[0]
    assert 0<a<D*L and 0<=s<=c<=D
    d,U=a,c
    # Each entry is (signed mass, start tick, end tick).
    A=[(Q(a,D),0,a),(-Q(1),0,D)]
    C=[(Q(c,D),0,c)]
    for k in range(1,N+1):
        r2=x*y*Q(k*k,N*N)
        if k<N:
            a1,c1,s1=pts[k]
            assert 0<=s1<c1<=D and 0<a1<L*D
            d1=floor(a1-D**2*r2/(c1-s1))
            U1=ceil(c1+D**2*r2/(D*L-a1))
        else:
            a1,c1,s1,d1,U1=D*x,D*y,0,0,D
        assert a1>a and 0<=d1<=a1 and c1<=U1<=D
        assert (a1-d1)*(c1-s1)>=D**2*r2
        assert (D*L-a1)*(U1-c1)>=D**2*r2
        da=Q(a1-a,D)
        dc=Q(c1-c,D)
        W=max(dc,x*y/(N*N*da))
        K=W-dc
        assert W>0 and K>=0 and da*W>=x*y/(N*N)
        A.append((da,d,d1))
        C.extend([(W,s,s1),(-K,U,U1)])
        a,c,s,d,U=a1,c1,s1,d1,U1
    return A,C

AC=[polygon(row) for w,row in paths]
knots=sorted({0,D}|{t for ac in AC for M in ac for w,l,r in M for t in [l,r] if 0<=t<=D})
print('Sum of integer weights:',sum(weights))
assert len(knots)==2524
print('Number of knots:',len(knots))
atoms=[(mass,l,r) for A,C in AC for mass,l,r in A+C if l==r]
print('Constant levels with positive abscissa:',sum(l>0 for _,l,r in atoms))
print('Zero-level atoms with nonzero weight:',sum(mass!=0 for mass,l,r in atoms))
assert all(l==0 for _,l,r in atoms)
def tails(M,rounding):
    val=0
    slope=defaultdict(int)
    for w,l,r in M:
        if not w: continue
        l,r=sorted((l,r))
        if l==r:
            assert l==0 # ignored only because f'(0)=0
            continue
        # The tail equals w*(r-max(z,l))_+/(r-l), including negative w.
        dens=rounding(UNIT*w/(r-l))
        val+=dens*(r-l)
        slope[l]-=dens
        slope[r]+=dens
    out=[]
    prev=0
    grad=0
    for z in knots:
        val+=grad*(z-prev)
        out.append(val)
        grad+=slope[z]
        prev=z
    return out

lo=[tails(A+C,floor) for A,C in AC]
margins=[Q(sum(v*w for v,w in zip(data,weights)),sum(weights)*UNIT) for data in zip(*lo)]
print('q',q,'P',P,'paths',len(paths),'edges each',N,'knots incl. 0 and 1',len(knots))
print('Lower bound on the mixed tail on [0+,1] in units 10^-15:',floor(min(margins)*10**15))
assert min(margins)>Q(38,10**6)
upper=[(tails(A,ceil),tails(C,ceil)) for A,C in AC]
failed={}
for i,(a,c) in enumerate(upper):
    for j,(b,d) in enumerate(upper):
        # A_i + C_j and A_j + C_i are the two tails if each receiver picks just one path.
        fail,z=min((min(u+v,w+t),z) for z,u,v,w,t in zip(knots,a,d,b,c))
        if fail<0: failed[i,j]=(fail,z)
print('Pure ordered pairs ruled out by an upper bound < 0:',len(failed),'out of',len(upper)**2)
print('Largest over pure pairs of an upper bound on the worst tail in units 10^-15:',
      ceil(Q(max(f for f,z in failed.values())*10**15,UNIT)))
assert len(failed)==len(paths)**2
assert 1000*max(f for f,z in failed.values()) < -151*UNIT
# Lower-bound the best pair's minimum to establish strict separation from every other pair.
assert min(lo[3]) > max(f for key,(f,z) in failed.items() if key!=(3,3))
# Re-evaluate one obstruction for each pair directly with unrounded rational arithmetic.
def direct(M,z):
    v=Q(0)
    for mass,left,right in M:
        left,right=sorted((left,right))
        if right>z:
            v+=mass*Q(right-max(z,left),right-left)
    return v
for (i,j),(failure,z) in failed.items():
    A,C=AC[i]
    B,Dj=AC[j]
    worst=min(direct(A+Dj,z),direct(B+C,z))
    assert worst <= Q(failure,UNIT) < 0
print('All pure negative witnesses confirmed directly by rational summation.')
i,j=max(failed,key=lambda k:failed[k][0])
print('Best pure upper bound, one-based pair and failing abscissa:',(i+1,j+1), Q(failed[i,j][1],D))
print('Smallest mixed lower bound at abscissa',Q(knots[margins.index(min(margins))],D))
print('PASS. Only the specified paths and their fixed diagonal estimates are compared.')

# Independent check of the four-parameter extension for the same corner.
def weighted_lower(component):
    return [sum(w*v for w,v in zip(weights,data))
            for data in zip(*(tails(ac[component],floor) for ac in AC))]
a,c=weighted_lower(0),weighted_lower(1)
best=min(a[0],a[0]+c[0])
ratio=Q(0)
for i in range(len(knots)-1,0,-1):
    ratio=min(ratio,Q(c[i],knots[i]))
    best=min(best,a[i]+knots[i]*ratio)
assert best*10**6 > 38 * sum(weights)*UNIT
print('Corner check, lower bound in units of 10^-15:',floor(Q(best,sum(weights)*UNIT)*10**15))
print('PASS for both users subject to q_i P_i <=',P*q,'and q_i B_i/B_j <=',q)
