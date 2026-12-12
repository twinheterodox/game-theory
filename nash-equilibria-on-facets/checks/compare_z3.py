"""Independently enumerate the block zeros using Z3's exact real arithmetic."""

from collections import Counter
from itertools import combinations, permutations, product
from math import prod

from z3 import If, Or, Real, RealVal, SolverFor, is_int_value, sat, simplify, substitute, unsat


X = tuple(Real(f"x{i}") for i in range(5))
MIX = None
STATES = (0, 1, MIX)


def forms():
    u, v, y, t, s = X
    g = (u - RealVal("1/3")) * (v - RealVal("7/12"))
    left = (v - RealVal("1/3"), u - RealVal("11/67"),
            *(v - RealVal("1/4") - u/2 - k*g/100 - RealVal(k*k)/100000 for k in (1, 2, 3)))
    x = (12*s - 1)/10
    height = 10*t - 5
    a = (252*x + 126)*height - 379*x + 58
    b = (6426 - 5355*x)*height + 1910*x - 3192
    n = (x + 1)*height - 2*x + RealVal("2/9")
    f = (1-y)*a + y*b
    right = (f, f + (y - RealVal("19/20"))*n, height-x,
             (x - RealVal("1/20"))*(y - RealVal("3/5")), y-height)
    return left, right


def parity(order):
    inversions = sum(a > b for a, b in combinations(order, 2))
    return (-1)**inversions


def determinant(matrix):
    n = len(matrix)
    return sum(parity(p)*prod(matrix[i][j] for i, j in enumerate(p))
               for p in permutations(range(n)))


def diff(f, x):
    return simplify(substitute(f, (x, RealVal(1))) - substitute(f, (x, RealVal(0))))


def sign_at(model, expr):
    value = model.eval(If(expr > 0, 1, If(expr < 0, -1, 0)), model_completion=True)
    assert is_int_value(value)
    return value.as_long()


def blocks(equations, variables):
    result = {}
    for state in product(STATES, repeat=len(variables)):
        fixed = [(x, RealVal(c)) for x, c in zip(variables, state) if c is not MIX]
        free = tuple(x for x, c in zip(variables, state) if c is MIX)
        restricted = [simplify(substitute(equation, *fixed)) for equation in equations]
        cells = result[state] = []
        for rows in combinations(range(5), len(free)):
            jac = determinant([[diff(restricted[i], x) for x in free] for i in rows])
            solver = SolverFor("QF_NRA")
            solver.add(*[constraint for x in free for constraint in (x > 0, x < 1)])
            solver.add(*[restricted[i] == 0 for i in rows])
            while (status := solver.check()) == sat:
                model = solver.model()
                signs = tuple(sign_at(model, f) for f in restricted)
                assert tuple(i for i, value in enumerate(signs) if value == 0) == rows
                det_sign = sign_at(model, RealVal(1) if not free else jac)
                assert det_sign in (-1, 1)
                cells.append((signs, rows, det_sign))
                solver.add(Or(*[x != model.eval(x, model_completion=True) for x in free]))
            assert status == unsat, solver.reason_unknown()
    return result


def enumerate_profiles():
    left, right = forms()
    lfaces, rfaces = blocks(left, X[:2]), blocks(right, X[2:])
    indices = Counter()
    support_counts = Counter()
    for (ls, lcells), (rs, rcells) in product(lfaces.items(), rfaces.items()):
        state = ls + rs
        required = tuple(0 if c is MIX else 2*c-1 for c in state)
        for (lsigns, lrows, ldet), (rsigns, rrows, rdet) in product(lcells, rcells):
            if tuple(a*b for a, b in zip(lsigns, rsigns)) != required:
                continue
            k = state.count(MIX)
            order = lrows + rrows
            scalars = prod(rsigns[i] for i in lrows) * prod(lsigns[i] for i in rrows)
            index = (-1)**k * parity(order) * scalars * ldet * rdet
            assert index in (-1, 1)
            indices[k, index] += 1
            support_counts[state] += 1
    return indices, support_counts


def check():
    indices, counts = enumerate_profiles()
    layers = [indices[k, 1] + indices[k, -1] for k in range(6)]
    pos, neg = (sum(indices[k, sign] for k in range(6)) for sign in (1, -1))
    faces = [[counts[tuple(c if i == j else MIX for i in range(5))] for c in (0, 1)]
             for j in range(5)]
    print("Z3 equilibria by number of mixers:", layers)
    print("Facet counts by player:", faces)
    print("Positive and negative indices:", pos, neg)
    assert layers == [2, 0, 5, 20, 54, 44]
    assert faces == [[9, 9], [0, 0], [9, 9], [0, 0], [9, 9]]
    assert pos-neg == 1
    return counts



if __name__ == "__main__":
    import runpy
    from pathlib import Path

    if not __debug__:
        raise RuntimeError("Enable assertions.")
    z3_counts = check()
    sympy_counts = runpy.run_path(str(Path(__file__).with_name("count_supports.py")))["main"]()
    assert len(sympy_counts) == 243
    assert all(z3_counts[state] == n for state, n in sympy_counts.items())
    print("All 243 supports agree.")
