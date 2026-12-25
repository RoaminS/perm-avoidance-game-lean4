"""Finite tests of the support argument. Standard library only, independent of Lean."""
from itertools import permutations, combinations, product
from functools import lru_cache
import json

if not __debug__:
    raise RuntimeError("Assertions required")

def rank(a):
    s = sorted(a)
    return tuple(s.index(x) for x in a)

def contains(s,p):
    # Quantify over all strict embeddings and all ordered index pairs as in Contains.
    return any(all((p[i]<p[j]) == (s[f[i]]<s[f[j]])
                   for i in range(len(p)) for j in range(len(p)))
               for f in combinations(range(len(s)),len(p)))

@lru_cache(None)
def shadow(s,k):
    return {rank(t) for t in combinations(s,k)}

def inflate(p,x,y,down,keep,n):
    # Labels in keep retain their coordinates. All other labels form one interval.
    b = n-len(keep)
    pts = [(2*i,2*p[i]) for i in keep]
    pts.extend((2*x-1,2*y-1,j,-j if down else j) for j in range(b))
    return rank([(t[1],t[-1]) for t in sorted(pts)])

def test(p,x,y,d,n):
    k = len(p)
    full = tuple(range(k))
    old = inflate(p,x,y,d,full,2*k)
    sh = shadow(old,k)
    pair = {p,p[::-1]}
    assert p in sh and len(pair)==2
    for m in range(k+1):
        for keep in combinations(full,m):
            t = inflate(p,x,y,d,keep,n)
            ts = shadow(t,k)
            if not ts & pair:
                continue
            assert len(ts & pair)==1 and ts <= sh
            reply = t[::-1] if p in ts else t
            rs = shadow(reply,k)
            assert p[::-1] in rs and p not in rs
            assert rs <= sh | {q[::-1] for q in sh}
            return m
    raise AssertionError('no support')

def check_minima(p,x,y,down):
    # Independently enumerate the order type attached to EVERY choice of
    # exceptional points, including nonunique minimizers. Compute each rank
    # by counting predecessors rather than sorting the inflated permutation.
    k=len(p)
    pairs={p,p[::-1]}
    hits=[]
    types=set()
    for m in range(k+1):
        for keep in combinations(range(k),m):
            lo=sum(p[i]<y for i in keep)
            idx=sum(i<x for i in keep)
            a=[sum(p[j]<p[i] for j in keep)+(k-m)*(p[i]>=y) for i in keep]
            block=list(range(lo,lo+k-m))
            a[idx:idx]=block[::-1] if down else block
            t=tuple(a)
            assert t==inflate(p,x,y,down,keep,k)
            types.add(t)
            if t in pairs:
                hits.append((keep,t))
    assert hits and types==shadow(inflate(p,x,y,down,range(k),2*k),k)
    size=len(hits[0][0])
    minima=[(s,t) for s,t in hits if len(s)==size]
    for s,t in minima:
        assert shadow(inflate(p,x,y,down,s,2*k+2),k) & pairs == {t}
    return len(minima)

def mutations():
    rejected = 0
    p = (0,2,1)
    assert p != p[::-1] and not contains(p,p[::-1])
    rejected += 1
    assert not contains((0,1),p)
    rejected += 1
    # Retaining every exception can leave both orientations present.
    assert {p,p[::-1]} <= shadow(inflate(p,3,0,False,range(3),6),3)
    rejected += 1
    # Replacing a short block by a long one can create a new pattern.
    assert not shadow((5,4,3,0,1,2),3) <= shadow((4,3,2,0,1),3)
    rejected += 1
    # Dropping reversal closure can forbid the only reply.
    assert contains(p,p) and not any(contains(s,p[::-1]) for s in [p])
    rejected += 1
    # A singleton of increasing permutations is downward closed in
    # k-pattern support at the theorem threshold but lacks its reversal.
    assert shadow(tuple(range(257)),3)=={(0,1,2)}
    rejected += 1
    assert rejected==6
    return rejected

if __name__ == '__main__':
    out = {'mutations':mutations()}
    for k in (3,4,5):
        cases = reduced = diff = minima = 0
        for p in permutations(range(k)):
            for s in permutations(range(k+1)):
                assert contains(s,p) == (p in shadow(s,k))
                diff += 1
            for x,y,d in product(range(k+1),range(k+1),[False,True]):
                minima += check_minima(p,x,y,d)
                for n in (2*k,2*k+1,2*k+2):
                    reduced += test(p,x,y,d,n)<k
                    cases += 1
        out[k] = dict(minima=minima,cases=cases,reduced=reduced,differential=diff)
        shadow.cache_clear()
    print(json.dumps(out,indent=2))
