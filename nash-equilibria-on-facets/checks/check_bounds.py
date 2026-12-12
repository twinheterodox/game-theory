"""Check the finite parts of the pair bound and the quadratic sign test."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import prod

from sympy import Poly, expand, symbols


def derangements(players):
    for images in permutations(players):
        if all(i != j for i, j in zip(players, images)):
            yield dict(zip(players, images))


def inserted_labels():
    # The pair argument compares two labels that can each occur 0, 1 or 2 times.
    for a, b in product(range(3), repeat=2):
        repeats = int(a == 2 and b > 0) + int(b == 2 and a > 0)
        assert repeats == max(0, a+b-2)

    players = tuple(range(5))
    blocks = ((0, 1), (2, 3), (4,))
    interior = {tuple(p.values()) for p in derangements(players)}
    assert len(interior) == 44
    # A mark specifies a pair block and a set of two assigned rows
    # for which there is no common interior root in that block.
    sources = defaultdict(list)
    for pair in blocks[:2]:
        for i, k in permutations(pair):
            mixers = tuple(x for x in players if x != i)
            for p in derangements(mixers):
                j = next(r for r in mixers if p[r] == k)
                assert j not in pair
                swap = {i: k, k: i}
                other = {swap.get(r, r): swap.get(v, v) for r, v in p.items()}
                assert other[j] == i and k not in other
                assert all(r != v for r, v in other.items())
                full = p | {j: i, i: k}
                label = tuple(full[r] for r in players)
                assert label in interior
                assert (pair, i, j) not in sources[label]
                sources[label].append((pair, i, j))
                assert {r for r in players if full[r] in pair} == {i, j}
                recovered = {r: (k if full[r] == i else full[r]) for r in mixers}
                assert recovered == p

    options = Counter(item for group in sources.values() for item in group)
    assert len(options) == 12 and set(options.values()) == {3}
    # A facet repetition needs actual roots on every complementary block.
    # A label with two marked blocks is lost but cannot be used by either.
    for bits in product((False, True), repeat=len(options)):
        marked = {m for m, flag in zip(options, bits) if flag}
        available = 0
        used = []
        for label in interior:
            impossible = [m for m in sources[label] if m in marked]
            if not impossible:
                available += 1
            for source in impossible:
                if all(m[0] == source[0] for m in impossible):
                    used.append(label)
        assert len(set(used)) == len(used)
        assert available + len(used) + 5*9 <= 89
    print("Pair blocks: 36 insertions and 4096 sets of impossible intersections.")


def product_game(m):
    players = tuple(range(m))
    b = [Fraction(i+1, m+1) for i in players]
    counts = []
    for fixed in (None, *players):
        mixers = tuple(i for i in players if i != fixed)
        accepted = set()
        for p in derangements(mixers):
            x = {p[i]: b[i] for i in mixers}
            for end in ((None,) if fixed is None else (0, 1)):
                if fixed is not None:
                    x[fixed] = end
                    value = prod(x[j] - b[fixed] for j in mixers)
                    assert value == prod(b[h] - b[fixed] for h in mixers) != 0
                    if (2*end-1)*value < 0:
                        continue
                for i in mixers:
                    assert [j for j in players if j != i and x[j] == b[i]] == [p[i]]
                profile = tuple(x[i] for i in players)
                assert profile not in accepted
                accepted.add(profile)
        counts.append(len(accepted))
    d = [1, 0]
    while len(d) <= m:
        d.append((len(d)-1)*(d[-1]+d[-2]))
    assert counts == [d[m]] + [d[m-1]]*m
    print(m, "players, product game, interior plus all facets:", sum(counts))


def quadratic():
    x, y, z = symbols("x y z")
    alpha, beta, gamma, delta = symbols("alpha beta gamma delta")
    a, b, c, d = symbols("a b c d")
    f = alpha + beta*y + gamma*z + delta*y*z
    q = alpha*b*d - beta*b*c - gamma*a*d + delta*a*c
    # Substitution without assuming nonzero slopes.
    assert expand(q.subs({a: -b*z, c: -d*y}) - b*d*f) == 0
    affine = {v: u + x*w for v, (u, w) in
              ((v, symbols(f"{v}0 {v}1")) for v in (a, b, c, d))}
    assert Poly(q.subs(affine), x).degree() == 2
    allowed = 0
    for b0, b1, d0, d1 in product((-1, 1), repeat=4):
        # Strict incentives give f negative at 0 and positive at 1.
        if -b0*d0 == b1*d1:
            assert (b0 != b1) != (d0 != d1)
            allowed += 1
    assert allowed == 8
    print("Quadratic identity and 16 endpoint slope sign patterns checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    inserted_labels()
    for players in range(3, 8):
        product_game(players)
    quadratic()
