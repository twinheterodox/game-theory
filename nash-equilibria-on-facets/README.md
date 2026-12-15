# A five-player binary game with 44 fully mixed Nash equilibria and nine on each of six facets

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/nash-equilibria-on-facets.pdf) · [LaTeX source](paper/nash-equilibria-on-facets.tex) · [Verification archive](output/pdf/nash-equilibria-on-facets-checks.zip)

## Seven maxima in one game

Each of five players has two actions. In 44 equilibria everyone randomizes. Now choose player 0, 2 or 4 and fix that player at either action. In each of the six cases there are nine equilibria in which the other four players randomize and the fixed player strictly prefers that action. These seven counts simultaneously attain the individual upper bounds for regular equilibria.

The 98 equilibria on those seven supports belong to a game with **125 equilibria in all**, all regular. The counts persist under small changes to the payoff table.

**Six full facets are optimal** if all 44 regular fully mixed equilibria are present and all payoff differences factor across the same partition into blocks of two and three players. Without that factorization, whether a fourth opposite pair can be full remains open.

If the common partition has blocks of size at most two, the interior and **all ten facets** together contain at most **89 regular equilibria**. This bound holds for any interior count. Ordinary product games attain it.

## Guide to the paper

- **Sections 1–4** extend the [earlier three-facet construction](https://hexagonmath.org/2612.00235v2) to four facets for every game size from four players up. For at least five players, they show why changing one product row cannot suffice. Proposition 7 gives the sharp bound for pairs and singletons.
- **Sections 5–6** give the five-player game, establish the seven maxima by rational sign tests and prove the upper bound of six individual full facets. The proof uses a restriction on which facets of a three-player game can contain regular equilibria.
- **Section 7** shows that for four or more players, a full list of regular fully mixed equilibria determines each player's payoff difference up to a nonzero scalar.
- **Sections 8–10** verify the remaining counts and ask whether a fourth opposite pair can be attained without the factorization assumption.

## Lean

[Verified targets and proof sources](https://github.com/twinheterodox/game-theory/blob/de1725cf9cf89fc907d8d9d69492d2873952f242/nash-equilibria-on-facets/lean/README.md) · [Current project](lean/README.md)

Lean proves the obstruction for a bilinear three-player system, the resulting count under the facet restrictions, and two interior intersections of each indicated pair of left factors.

The obstruction uses the nonzero cofactor alternative for a regular zero and explicit interior, endpoint and sign conditions. The count assumes the cyclic restrictions and the bound on left facets. The five-player support reduction, right factors, complete root counts and regularity of the constructed game remain outside the proof.

## Reproduce the paper

From this directory, using Python with SymPy and a TeX installation including pdfLaTeX, TikZ and microtype, run

~~~sh
python3 tools/build_paper.py
~~~

The build uses the repository license, compiles the paper twice in clean directories, compares the PDFs and runs the four standard checks from an extracted ZIP. The [verification guide](checks/README.md) describes the separate Z3 comparison.

[Build record](paper/build-record.json) · [Sources](sources/README.md) · [Review scope](review/README.md)

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE).
