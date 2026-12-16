module

public import NashFacets.ProductGame
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


def level (i : ι) : ℚ := 1/5 + (((Fintype.equivFin ι) i).val + 1 : ℚ) /
    (5 * (Fintype.card ι + 1 : ℚ))

def base (i : ι) := (level i : ℝ)

omit [DecidableEq ι] in
theorem base_inj : Injective (base : ι → ℝ) := by
  intro i j he
  have h := Rat.cast_injective (α := ℝ) he
  unfold level at h
  have hn : (5 * (Fintype.card ι + 1 : ℚ)) ≠ 0 := by positivity
  have hh := add_right_cancel (div_left_inj₀ hn |>.mp (add_left_cancel h))
  exact (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (R := ℚ) hh))

omit [DecidableEq ι] in
theorem base_range (i : ι) : 1/5 < base i ∧ base i < 2/5 := by
  have h : (((Fintype.equivFin ι) i).val : ℝ) < Fintype.card ι := by
    exact_mod_cast ((Fintype.equivFin ι) i).isLt
  unfold base level
  push_cast
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · have hp : 0 < 5 * ((Fintype.card ι : ℝ)+1) := by positivity
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hp]
    linarith

omit [DecidableEq ι] in
theorem base_internal : Internal (base : ι → ℝ) := fun i =>
  ⟨by linarith [(base_range i).1], by linarith [(base_range i).2]⟩

def AtVertices (f : System ι ℝ) := ∀ i (a : ι → Bool), ∃ q : ℚ, (q : ℝ) = f i (action ∘ a)

omit [Fintype ι] [DecidableEq ι] in
theorem AtVertices.rational {f : System ι ℝ} (h : AtVertices f) : RationalGame (tabulate f) := by
  intro i a
  unfold tabulate
  split
  · exact h i a
  · exact ⟨0,by simp⟩

theorem base_vertices : AtVertices (thresholds (base : ι → ℝ)) := by
  intro i a
  refine ⟨∏ j ∈ opp i, ((if a j then (1:ℚ) else 0) - level i),?_⟩
  simp [thresholds,base,factors,action,apply_ite Rat.cast]

theorem sharp_pairs {κ : Type} [Fintype κ] [DecidableEq κ] (c : ι → κ)
    (hc : Factors.SmallBlocks c) :
    ∃ u : Game ι, RationalGame u ∧ (∃ g : Factors c, rows u = g.game) ∧
      total univ (rows u) =
        numDerangements (Fintype.card ι) + Fintype.card ι * numDerangements (Fintype.card ι - 1) := by
  refine ⟨tabulate (thresholds base),base_vertices.rational,?_⟩
  rw [tabulate_rows (thresholds_fit _)]
  refine ⟨⟨thresholdFactors c base,(threshold_formula _ _).symm⟩,?_⟩
  apply le_antisymm _ (product_lower base_inj base_internal)
  rw [← threshold_formula c]
  exact Factors.small_bound _ hc

theorem five_sharp {κ : Type} [Fintype κ] [DecidableEq κ] (c : Fin 5 → κ)
    (hc : Factors.SmallBlocks c) :
    (∀ g : Factors c, total univ g.game ≤ 89) ∧
      ∃ u : Game (Fin 5), RationalGame u ∧ (∃ g : Factors c, rows u = g.game) ∧
        total univ (rows u) = 89 := by
  have he : numDerangements (Fintype.card (Fin 5)) + Fintype.card (Fin 5) *
      numDerangements (Fintype.card (Fin 5) - 1) = 89 := by decide
  rw [← he]
  exact ⟨fun g => g.small_bound hc,sharp_pairs c hc⟩

end NashFacets
