module

public import NashFacets.TrioLabels

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace SplitFive


variable {g : Factors block}

def fullSides (f : System I ℝ) (i : I) := tally fun b => Full (facet i b) f

theorem right_bound (h : Full inside g.game) :
    fullSides g.game 2 + fullSides g.game 3 + fullSides g.game 4 ≤ 4 := by
  obtain ⟨p,hp,he⟩ := labels h
  exact (Trio.bound (i:=2) (j:=3) (k:=4) (by decide)
    (by decide) (by decide) (by decide) g.along hp (fun i b => Full (facet i b) g.game) he).1

theorem full_charge {f : System I ℝ} (hf : Along opp f) (i : I) :
    9 * fullSides f i ≤ sides i f := by
  classical
  have H (b) : 9 * (if Full (facet i b) f then 1 else 0) ≤ count (facet i b) f := by
    split
    next h =>
      rw [h.count_eq hf,facet_size]
      exact le_rfl
    next => simp
  unfold fullSides sides tally
  rw [mul_add]
  exact Nat.add_le_add (H false) (H true)

theorem six (h : Full inside g.game) : ∑ i, fullSides g.game i ≤ 6 := by
  have left := g.full_pair_le (i:=0) (k:=1) (by unfold Factors.Pair; decide) h
  change sides 0 g.game + sides 1 g.game ≤ 18 at left
  have h₀ := full_charge g.along 0
  have h₁ := full_charge g.along 1
  have hr := right_bound h
  rw [Fin.sum_univ_five]
  omega

end SplitFive

end NashFacets
