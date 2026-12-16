module

public import NashFacets.Partners

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

namespace Factors
variable (g : Factors c)

open scoped Classical

def SmallBlocks (c : ι → κ) := ∀ i, Single c i ∨ ∃ k, Pair c i k

theorem combined_bound (P : Finset ι) :
    let d := numDerangements (Fintype.card ι - 1)
    total P g.game + ∑ i ∈ P, rebate c P i d ≤
      numDerangements (Fintype.card ι) + 2 * P.card * d := by
  have h := g.interior_loss P
  have h' := g.expense_sum P
  dsimp only at h' ⊢
  rw [mul_assoc 2,mul_left_comm 2]
  unfold total
  omega

/-- The selected-pair set counts both members, hence twice the number of pairs. -/
theorem pair_bound (P : Finset ι) :
    total P g.game ≤ numDerangements (Fintype.card ι) +
      (2 * P.card - (P.filter (Single c)).card - (P.filter (Paired c P)).card) *
        numDerangements (Fintype.card ι - 1) := by
  have h := g.combined_bound P
  dsimp only at h
  unfold rebate at h
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  change total P g.game + ((P.filter (Single c)).card * numDerangements (Fintype.card ι - 1)
    + (P.filter (Paired c P)).card * numDerangements (Fintype.card ι - 1)) ≤ _ at h
  rw [Nat.sub_mul,Nat.sub_mul]
  omega

theorem small_bound (hc : SmallBlocks c) :
    total univ g.game ≤ numDerangements (Fintype.card ι) +
      Fintype.card ι * numDerangements (Fintype.card ι - 1) := by
  have he (i : ι) (d : ℕ) : rebate c univ i d = d := by
    rcases hc i with hs|⟨k,hk⟩
    · have hn : ¬ Paired c univ i := by
        rintro ⟨k,_,hk⟩
        exact hk.1 (hs k hk.eq).symm
      simp [rebate,hs,hn]
    · exact hk.rebate_eq (mem_univ _) _
  have h := g.combined_bound univ
  simp only [he,sum_const,card_univ,smul_eq_mul,mul_assoc] at h
  omega

theorem full_pair_le {i k : ι} (hp : Pair c i k) (h : Full inside g.game) :
    sides i g.game + sides k g.game ≤ 2 * numDerangements (Fintype.card ι - 1) := by
  have hb := g.interior_loss {i,k}
  rw [h.count_eq g.along,mixers_inside,card_univ,sum_pair hp.1] at hb
  have he := g.pair_score hp
  omega

end Factors

end NashFacets
