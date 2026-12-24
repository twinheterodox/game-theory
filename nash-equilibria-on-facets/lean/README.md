# A five-player binary game with 44 fully mixed Nash equilibria and nine on each of six facets

[Paper](../output/pdf/nash-equilibria-on-facets.pdf) · [Hexagon 2612.01451v1](https://hexagonmath.org/2612.01451v1) · [Statements](NashFacetsChallenge.lean) · [Proofs](NashFacets/) · [Metadata](formalization.yaml)

Lean proves Theorems 1–3 and Propositions 6 and 7. It checks the rational game on all 243 supports, proves that all 125 equilibria are regular and shows that the entire table persists under small changes in payoffs.

## Where the 125 equilibria occur

| Players mixing | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Equilibria | 2 | 0 | 5 | 20 | 54 | 44 |

The [explicit game](NashFacets/Example.lean) has nine equilibria on each facet fixing player 0, 2 or 4. These six facets and the interior account for 98 equilibria. [The support table](NashFacets/Forecast.lean) specifies a count for every pattern of pure actions and mixers. [The final proof](NashFacets/Attainment.lean) shows that every equilibrium is regular and that all these counts persist in a neighborhood in the space of payoff tables.

The [support model](NashFacets/Support.lean) uses weak incentives for Nash equilibria and strict incentives for regular equilibria. A pure coordinate contributes its own identity equation, leaving the active Jacobian test unchanged. Lean checks [rational certificates](NashFacets/Validation.lean) and [the census](NashFacets/Census.lean) directly. Bounds on simple roots and [exhaustion](NashFacets/Exhaust.lean) exclude additional roots, including singular ones. The proof does not depend on running the paper's Python programs.

## What the upper bounds require

The six-facet limit assumes 44 regular interior equilibria and the common partition into two and three players. For pairs and singletons the sharp bound of 89 counts the interior and **all** facets, regardless of the interior count. A matching for a fixed allocation is a choice of one bijection in every block. On a full support, fix a compatible allocation of positive capacity. Every real common zero of the selected factor equations is simple, lies in the relative interior of the support and satisfies all strict incentive tests for the pure players. Thus every such zero gives a regular equilibrium.

Proposition 6 starts at five players. The Lean inequality `Ordinary.one_row_bound` also holds below five. For three players with two product rows, it bounds the combined number of regular equilibria in the interior and on the four facets fixing either of those two players by four.

For four or more players, [payoff recovery](NashFacets/Rigidity.lean) uses only a maximal list of regular interior equilibria. It determines each payoff difference up to a nonzero multiplier. The proof uses [polynomial descent](NashFacets/Descend.lean) in place of the cohomology argument in the paper. For three players the same list can arise from nonproportional payoff differences. The question about eight full facets without a factorization assumption remains open.

## Compared statements

The names below are in the namespace `NashFacets`.

| Lean theorem | Result |
| --- | --- |
| [`capacity_bound`](NashFacets/Capacity.lean) | Section 2, Lemma 4. Simple common zeros for any sets of allowed variables |
| [`rows_fit`](NashFacets/Payoffs.lean) | Section 1. Payoff differences are multiaffine in the opponents |
| [`tabulate_rows`](NashFacets/Payoffs.lean) | Section 1. Pure outcome tables realize the prescribed rows |
| [`Regular.nash`](NashFacets/Support.lean) | Section 1. Regular profiles satisfy the full Nash conditions |
| [`Attains.bound`](NashFacets/Support.lean) | Section 1. Derangement bound for any fixed support |
| [`regular_finite`](NashFacets/Mirror.lean) | Section 1. Finiteness of the regular equilibria on a support |
| [`Full.count_eq`](NashFacets/Mirror.lean) | Section 1. Exact count on a full support |
| [`Factors.pair_bound`](NashFacets/PairBound.lean) | Section 4, Proposition 7. Loss for selected singletons and pairs |
| [`Factors.small_bound`](NashFacets/PairBound.lean) | Section 4, Proposition 7. Upper bound for blocks of size at most two |
| [`Factors.allocation_bound`](NashFacets/Saturate.lean) | Section 2, Lemma 5. Bound for the selected factor equations |
| [`Factors.filled`](NashFacets/Saturate.lean) | Section 2, Lemma 5. Full supports saturate every compatible allocation |
| [`Factors.all_combinations`](NashFacets/Saturate.lean) | Section 2, Lemma 5. Every real common zero under a compatible allocation of positive capacity on a full support is simple and regular |
| [`sharp_pairs`](NashFacets/Sharp.lean) | Section 4, Proposition 7. Rational attainment for pairs and singletons |
| [`five_sharp`](NashFacets/Sharp.lean) | Section 4, Proposition 7. Sharp bound of 89 for five players |
| [`Ordinary.one_row_bound`](NashFacets/OneBound.lean) | Section 4, Proposition 6. Loss with one unrestricted row, including games with fewer than five players |
| [`Ordinary.five_loss`](NashFacets/Necessity.lean) | Section 4. Bound of 78 for two chosen players out of five |
| [`Ordinary.two_special`](NashFacets/Necessity.lean) | Theorem 2. Necessity of two nonproduct rows from five players onward |
| [`four_facets`](NashFacetsSolution.lean) | Theorem 2. Rational construction of four full facets and open persistence for all m ≥ 4 |
| [`Trio.cube_faces`](NashFacets/CubeFaces.lean) | Section 6, Lemma 8. Four occupied facets force two opposite pairs |
| [`SplitFive.six`](NashFacets/Six.lean) | Theorem 1. Upper bound of six full facets for the two plus three factorization |
| [`rational_example`](NashFacetsSolution.lean) | Theorem 1 and Sections 5 and 8. Exact rational game, all 243 supports, regularity and persistence |
| [`payoff_recovery`](NashFacets/Rigidity.lean) | Theorem 3. All vanishing rows lie on the specified line |
| [`same_rows`](NashFacets/Rigidity.lean) | Section 7. The same maximal list determines the rows up to nonzero factors |
| [`Exception.two_evaluations`](NashFacetsSolution.lean) | Section 7. Two independent evaluations and nonproportional perturbations for three players |

The persistence, interpolation grid, column and capacity arguments adapt the earlier five-player Nash proof. The inverse and contraction arguments also draw on that project. All the required Lean code is included here. See the [pinned Apache-2.0 source](https://github.com/twinheterodox/game-theory/tree/8426d597cfe69aebd277f7f0f29d06f22262d51c/five-player-nash-bounds/lean).

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build NashFacetsSolution
lake build NashFacetsChallenge
sh compare.sh
```

The [Solution](NashFacetsSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof modules contain no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
