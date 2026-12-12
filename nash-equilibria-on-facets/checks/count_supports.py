"""Exact enumeration of all supports. Requires SymPy and enabled assertions.

An r-dimensional face in either coordinate block can set at most r rows
to zero. We prove this by testing every choice of r equations for simple
roots and checking that each remaining equation is nonzero there. Starting
with vertices also handles roots on the boundary of a larger face.
"""
from collections import Counter
from itertools import combinations, product
from sympy import Poly, Rational as Q, intervals, sign, symbols

u,v,y,t,s = symbols('u v y t s')
x,h = (12*s-1)/10, 10*t-5
a = (252*x+126)*h-379*x+58
b = (6426-5355*x)*h+1910*x-3192
n = (x+1)*h-2*x+Q(2,9)
f = (1-y)*a+y*b
left = (v-Q(1,3), u-Q(11,67),
        *(v-Q(1,4)-u/2-k*(u-Q(1,3))*(v-Q(7,12))/100-Q(k*k,100000)
          for k in (1,2,3)))
right = (f, f+(y-Q(19,20))*n, h-x, (x-Q(1,20))*(y-Q(3,5)), y-h)
players = range(5)
states = (0,1,None)

def root_signs(eq, tests):
    """Isolate all roots together. The label of a shared root lists every
    polynomial vanishing there. Each other sign is constant on its bracket.
    """
    polys = list(dict.fromkeys(p for p in [eq,*tests] if not p.is_zero))
    zz = [p.clear_denoms(convert=True)[1].primitive()[1] for p in polys]
    for (lo,hi), labels in intervals(zz,inf=0,sup=1,strict=True):
        if 0 not in labels or hi<=0 or lo>=1:
            continue
        assert 0<=lo<=hi<=1
        assert lo==hi or all(p.eval(lo) and p.eval(hi) for p in zz)
        signs = {p:(0 if i in labels else int(sign(zz[i].eval((lo+hi)/2))))
                 for i,p in enumerate(polys)}
        yield labels[0],lambda p:0 if p.is_zero else signs[p]

def check(signs, rows):
    assert tuple(i for i,z in enumerate(signs) if z==0)==rows
    return signs

def roots(forms, rows, free):
    """All roots in the open face, returned as sign lists with multiplicity."""
    if len(free)<=1:
        if free:
            w, = free
            g = forms[rows[0]]
            slope, const = g.diff(w), g.subs(w,0)
            if slope==0:
                assert const!=0
                return
            z = -const/slope
            if not 0<z<1:
                return
            forms = [p.subs(w,z) for p in forms]
        yield check(tuple(int(sign(p)) for p in forms),rows)
        return
    # The only unsplit triples have either T=X or T=Y. Substitute for t.
    active = rows
    if len(free)==3:
        pivot = 2 if 2 in rows else 4
        assert pivot in rows and free==(s,t,y) and 3 not in rows
        param,other = (s,y) if pivot==2 else (y,s)
        z = (x+5)/10 if pivot==2 else (y+5)/10
        assert forms[pivot].subs(t,z).expand()==0
        forms = [g.subs(t,z) for g in forms]
        active = tuple(i for i in rows if i!=pivot)
    else:
        param,other = free
    # Each equation is A_i(param) + B_i(param)*other = 0.
    def poly(expr):
        return Poly(expr,param,domain='QQ')
    A = [poly(g.subs(other,0)) for g in forms]
    B = [poly(g.diff(other)) for g in forms]
    i,j = active
    eliminant = A[i]*B[j]-A[j]*B[i]
    if eliminant.is_zero:
        assert B[i].is_zero and B[j].is_zero and A[i].gcd(A[j]).degree()==0
        return
    cross = {r:[aa*B[r]-bb*A[r] for aa,bb in zip(A,B)] for r in active}
    tests = [*A,*B,*(A[r]+B[r] for r in active),*cross[i],*cross[j]]
    for multiplicity,at in root_signs(eliminant,tests):
        r = next((k for k in active if at(B[k])),None)
        if r is None:
            assert at(A[i]) or at(A[j])
            continue
        orientation = at(B[r])
        if at(A[r])!=-orientation or at(A[r]+B[r])!=orientation:
            continue
        assert multiplicity==1
        yield check(tuple(at(g)*orientation for g in cross[r]),rows)

def faces(forms,coords):
    table = {}
    for state in product(states,repeat=len(coords)):
        fixed = {i:j for i,j in zip(coords,state) if j is not None}
        free = tuple(z for z in coords if z not in fixed)
        restricted = [g.subs(fixed) for g in forms]
        results = []
        for rows in combinations(players,len(free)):
            if len(coords)==2 or 3 not in rows:
                results.extend(roots(restricted,rows,free))
                continue
            # Split the two factors of right row 3. The unused factor
            # replaces row 3 in the list of required nonzero signs.
            for w,val,unused in [(s,Q(1,8),y-Q(3,5)),(y,Q(3,5),x-Q(1,20))]:
                if w not in free:
                    continue
                branch = [g.subs(w,val) for g in restricted]
                branch[3] = unused.subs(fixed)
                rest = tuple(z for z in free if z!=w)
                other = tuple(i for i in rows if i!=3)
                for signs in roots(branch,other,rest):
                    results.append((*signs[:3],0,signs[4]))
        table[state]=results
    return table

def main():
    assert all(not (l*r).has(w) for l,r,w in zip(left,right,(u,v,y,t,s)))
    L,R = faces(left,(u,v)), faces(right,(s,t,y))
    counts = {}
    for state in product(states,repeat=5):
        target = tuple(0 if j is None else 2*j-1 for j in state)
        counts[state] = sum(tuple(i*j for i,j in zip(l,r))==target
                            for l,r in product(L[state[:2]],R[state[4:1:-1]]))
    layers = [sum(n for state,n in counts.items() if state.count(None)==j) for j in range(6)]
    facet = [[counts[tuple(c if i==j else None for j in players)] for c in (0,1)] for i in players]
    triples = Counter(tuple(i for i,z in enumerate(tup) if z==0) for tup in R[None,None,None])
    capacities = [triples[key] for key in combinations(players,3)]
    assert capacities==[4,4,4,3,3,3,3,3,3,2]
    assert layers==[2,0,5,20,54,44] and facet==[[9,9],[0,0],[9,9],[0,0],[9,9]]
    print("Right triples in lexicographic order:", capacities)
    print("Supports checked:",len(counts))
    print("Counts by number of mixers:",layers)
    print("Facets by player, action 0 then 1:",facet)
    print("All equilibria regular. Total:",sum(layers))
    return counts

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
