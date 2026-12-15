# A three-player obstruction and intersections of Nash facet factors

[Hexagon 2612.01451v1](https://hexagonmath.org/2612.01451v1) · [Paper](../output/pdf/nash-equilibria-on-facets.pdf) · [Statements](NashFacetsChallenge.lean) · [Proofs](NashFacets.lean) · [Metadata](formalization.yaml)

Lean proves the obstruction for a bilinear three-player system, the resulting count under the facet restrictions, and two interior intersections of each indicated pair of left factors.

## Scope

The obstruction uses the nonzero cofactor alternative for a regular zero and explicit interior, endpoint and sign conditions. The count assumes the cyclic restrictions and the bound on left facets. The five-player support reduction, right factors, complete root counts and regularity of the constructed game remain outside the proof.

| Lean theorem | Part of the paper checked |
| --- | --- |
| [`elimination`](NashFacets.lean#L34) | Section 6, bilinear elimination identity |
| [`distinct_abscissas`](NashFacets.lean#L43) | Section 6, distinct first coordinates under the cofactor condition |
| [`slope_change`](NashFacets.lean#L82) | Section 6, change of sign of an affine slope |
| [`cube`](NashFacets.lean#L107) | Section 6, obstruction to occupying the remaining two directions |
| [`unused_factor`](NashFacets.lean#L144) | Section 5, unused left factor at an intersection |
| [`left_intersections`](NashFacets.lean#L151) | Section 5, two interior intersections of the left factors |
| [`six_bound`](NashFacets.lean#L180) | Section 6, six-facet bound under cyclic restrictions |

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build NashFacetsSolution
lake build NashFacetsChallenge
sh compare.sh
```

The [Solution](NashFacetsSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof module contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
