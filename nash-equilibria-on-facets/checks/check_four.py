"""Check the two exceptional rows by completing every derangement."""
from fractions import Fraction as Q
from itertools import permutations
from math import prod

def count(m):
    d = [1,0]
    for i in range(2,m+1):
        d.append((i-1)*(d[-1]+d[-2]))
    a,c = Q(1,10),Q(9,10)
    special = (0,m-1)
    ordinary = range(1,m-1)
    thresholds = {h:Q(1,5)+Q(h-1,5*(m-3)) for h in ordinary}
    scale = 7**(m-2)+1
    k = {0:Q(1,scale),m-1:Q(scale)}
    def row(i,x):
        if i in ordinary:
            return prod(x[j]-thresholds[i] for j in range(m) if j!=i)
        z = m-1-i
        return ((1-x[z])*prod(x[h]-a for h in ordinary)
                -k[z]*x[z]*prod(c-x[h] for h in ordinary))
    def derivative(i,j,x):
        return row(i,x|{j:Q(1)})-row(i,x|{j:Q(0)})
    counts=[]
    for fixed,end in [(None,None), (0,0), (0,1), (m-1,0), (m-1,1)]:
        active=[i for i in range(m) if i!=fixed]
        seen=set()
        for cols in permutations(active):
            if any(i==j for i,j in zip(active,cols)):
                continue
            pi=dict(zip(active,cols))
            x={pi[h]:thresholds[h] for h in ordinary}
            ratio=prod(((x[h]-a)/(c-x[h]) for h in ordinary if h in x),start=Q(1))
            free=[h for h in ordinary if h not in x]
            if fixed is not None:
                x[fixed]=Q(end)
                x[free[0]]=c if end else a
            elif len(free)==2:
                x[pi[0]],x[pi[m-1]]=a,c
            else:
                if free:
                    j,=[i for i in special if i in x]
                    target=k[j]*x[j]/(1-x[j])
                    x[free[0]]=(ratio*a+target*c)/(ratio+target)
                    ratio=target
                for j in special:
                    if j not in x:
                        x[j]=ratio/(ratio+k[j])
            assert all(0<x[i]<1 and row(i,x)==0 for i in active)
            if fixed is not None:
                assert (2*end-1)*row(fixed,x)>0
            for h in ordinary:
                assert [i for i in active if i!=h and x[i]==thresholds[h]]==[pi[h]]
            rest=[j for j in special if j in active]
            r=rest[0]
            det=derivative(r,pi[r],x)
            if len(rest)==2:
                q=rest[1]
                det=det*derivative(q,pi[q],x)-derivative(r,pi[q],x)*derivative(q,pi[r],x)
            assert det
            key=tuple(x[i] for i in range(m))
            assert key not in seen
            seen.add(key)
        assert len(seen)==d[len(active)]
        counts.append(len(seen))
    print(m,"players, interior then four facets:",counts)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for m in (4,5,6,7):
        count(m)
