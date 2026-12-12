# Exact checks for Nash equilibria on facets

Run these commands in the **checks** directory. The programs use assertions. Leave Python optimization disabled.

## Reproduce the table

We used Python 3.14.4 and SymPy 1.14.0. The last two programs in this group need SymPy. Install it in the active Python environment if needed.

~~~sh
python3 -m pip install sympy==1.14.0
python3 -I check_four.py
python3 -I check_intervals.py
python3 -I count_supports.py
python3 -I check_bounds.py
~~~

The combined output appears in [expected-output.txt](expected-output.txt).

| Program | Calculation |
| --- | --- |
| [check_four.py](check_four.py) | Completes every derangement in Section 3 for four through seven players. Checks the payoff equations, strict incentives, distinct profiles and reduced Jacobians using rational numbers. |
| [check_intervals.py](check_intervals.py) | Checks the ten left pairs, thirteen intersections and 45 rational sign brackets in Section 5. |
| [count_supports.py](count_supports.py) | Isolates real roots of univariate polynomials over the rationals. Checks simplicity and unused factors on each face of both blocks, then combines their signs for all 243 supports as explained in Section 8. |
| [check_bounds.py](check_bounds.py) | For the partition into two pairs and one singleton, verifies all 36 label insertions and the accounting for all 4,096 subsets of the 12 potentially missing pair intersections. Checks the equality construction in Proposition 7 for three through seven players and the quadratic identity and endpoint signs of Lemma 8. |

These finite checks supplement the general proofs in the paper. The fourth program treats the sets of impossible intersections as formal choices. It does not assert that every such set arises from a game. The hand proof of the seven maxima uses the sign tables in Section 5. The complete count of 125 also needs the smaller supports checked by the third program.

## Compare two exact enumerations

The additional [Z3 check](compare_z3.py) uses a separate transcription of the payoff differences. It enumerates each system of block equations directly in real arithmetic, excludes each root found and requires the remaining system to be unsatisfiable. It then runs the SymPy program and compares every support, including the ones with zero equilibria. Both calculations use the same mathematical decomposition into blocks.

~~~sh
python3 -m pip install z3-solver==5.5.0.0
python3 -I compare_z3.py
~~~

The last line should read **All 243 supports agree.** Both methods give 2, 0, 5, 20, 54 and 44 equilibria for zero through five mixing players, respectively. The two facets of each of players 0, 2 and 4 contain nine each. The other four facets have none. Facet counts refer to relative interiors.

The project code and recorded output are distributed under the Apache License, Version 2.0. The full license is at the archive or repository root. SymPy and Z3 are separate dependencies and retain their own licenses.
