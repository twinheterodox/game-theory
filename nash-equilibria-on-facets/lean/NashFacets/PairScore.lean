module

public import NashFacets.Loss

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

namespace Factors
variable (g : Factors c)

open scoped Classical

theorem score_le (i : ι) (σ : Equiv.Perm ι) : g.score i σ ≤ 2 := by
  unfold score
  split <;> split <;> omega

theorem score_pays {i k : ι} (h : Pair c i k) (σ : Equiv.Perm ι)
    (hi : g.score i σ = 2) (hk : 0 < g.score k (mirror i k σ)) : g.pays i σ := by
  unfold score at hi hk
  refine ⟨k,h,?_,?_,?_⟩
  · split at hi <;> split at hi <;> first | assumption | omega
  · split at hi <;> split at hi <;> first | assumption | omega
  · split at hk
    · exact ⟨false,by assumption⟩
    split at hk
    · exact ⟨true,by assumption⟩
    omega

theorem charge_score {i k : ι} (h : Pair c i k) (σ : Equiv.Perm ι) :
    g.score i σ + g.score k (mirror i k σ) ≤ 2 + (if g.pays i σ then 1 else 0)
      + (if g.pays k (mirror i k σ) then 1 else 0) := by
  have h₁ := g.score_le i σ
  have h₂ := g.score_le k (mirror i k σ)
  have h₃ := g.score_pays h σ
  have h₄ := g.score_pays h.symm (mirror i k σ)
  rw [mirror_inv] at h₄
  by_cases h₅ : g.score i σ + g.score k (mirror i k σ) ≤ 2
  · omega
  have h₆ := fun h => h₃ h (by omega)
  have h₇ := fun h => h₄ h (by omega)
  by_cases hi : g.score i σ = 2
  · rw [ite_eq_left (h₆ hi)]
    by_cases hk : g.score k (mirror i k σ) = 2
    · rw [ite_eq_left (h₇ hk)]; omega
    omega
  · rw [ite_eq_left (h₇ (by omega))]; omega

omit [Fintype κ] [DecidableEq κ] in
theorem mirror_sum (i k : ι) (f : Equiv.Perm ι → ℕ) :
    ∑ σ ∈ fixes i, f (mirror i k σ) = ∑ τ ∈ fixes k, f τ := by
  refine sum_bij' (fun σ _ => mirror i k σ) (fun τ _ => mirror k i τ)
    (fun _ hs => mem_fixes.mpr ((mem_fixes.mp hs).flip k))
    (fun _ hs => mem_fixes.mpr ((mem_fixes.mp hs).flip i))
    (fun _ _ => mirror_inv ..) (fun _ _ => mirror_inv ..) (fun _ _ => rfl)

theorem pair_score {i k : ι} (h : Pair c i k) :
    sides i g.game + sides k g.game ≤ 2 * numDerangements (Fintype.card ι - 1)
      + (g.losses i).card + (g.losses k).card := by
  have hle := sum_le_sum (s := fixes i) (fun σ _ => g.charge_score h σ)
  simp only [sum_add_distrib] at hle
  rw [mirror_sum i k (g.score k),mirror_sum i k (fun σ => if g.pays k σ then 1 else 0),
    sum_const,card_fixes,smul_eq_mul,mul_comm _ 2,← card_filter,← card_filter] at hle
  exact (Nat.add_le_add (g.side_score i) (g.side_score k)).trans hle

end Factors

end NashFacets
