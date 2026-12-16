module

public import NashFacets.Binary

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


variable {σ τ : Equiv.Perm ι}

structure Pins (i j : ι) (σ : Equiv.Perm ι) (x : Profile ι ℝ) : Prop where
  set : ∀ r ∈ others i j, x (σ r) = base r
  open1 : ¬ band (x (σ i))
  open2 : ¬ band (x (σ j))

theorem Pins.unique (h : Pins i j σ x) {r : ι} (_hr : r ∈ others i j)
    {u : ι} (he : x u = base r) : u = σ r := by
  obtain ⟨k,rfl⟩ := σ.surjective u
  have hk : band (x (σ k)) := by rw [he]; exact base_range _
  have hm := h.set k (mem_others.mpr ⟨fun e => h.open1 (e ▸ hk),fun e => h.open2 (e ▸ hk)⟩)
  exact congrArg σ (base_inj (hm.symm.trans he))

theorem Pins.diff (h : Pins i j σ x) {r : ι} (hr : r ∈ others i j)
    (hne : σ r ≠ r) (w : Profile ι ℝ) :
    diffRow (thresholds base r) x w = 0 ↔ w (σ r) = 0 := by
  have hu : σ r ∈ opp r := by simp [opp,hne]
  have hn : factors ((opp r).erase (σ r)) (fun _ => base r) x ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro u hmem
    exact sub_ne_zero.mpr fun he => (mem_erase.mp hmem).1 (h.unique hr he)
  rw [thresholds,factors_diff hu (h.set r hr),mul_eq_zero,or_iff_right hn]

theorem Pins.zero (h : Pins i j σ x) {r : ι} (hr : r ∈ others i j) (hne : σ r ≠ r) :
    thresholds base r x = 0 :=
  prod_eq_zero (show σ r ∈ opp r by simp [opp,hne]) (sub_eq_zero.mpr (h.set r hr))

theorem Pins.classify (h : Pins i j σ x) (h' : Pins i j τ x) (hne : i ≠ j) :
    σ = τ ∨ σ i = τ j ∧ σ j = τ i := by
  have he (r : ι) (hr : r ∈ others i j) : σ r = τ r := h'.unique hr (h.set _ hr)
  have hu (k : ι) (hk : k = i ∨ k = j) : σ k = τ i ∨ σ k = τ j := by
    obtain ⟨r,hr⟩ := τ.surjective (σ k)
    by_cases hri : r = i
    · exact Or.inl (by rw [← hri];exact hr.symm)
    by_cases hrj : r = j
    · exact Or.inr (by rw [← hrj];exact hr.symm)
    have her := σ.injective ((he r (mem_others.mpr ⟨hri,hrj⟩)).trans hr)
    rcases hk with rfl|rfl <;> contradiction
  rcases hu i (.inl rfl) with hi|hi <;> rcases hu j (.inr rfl) with hj|hj
  · exact (hne (σ.injective (hi.trans hj.symm))).elim
  · left
    apply Equiv.ext
    intro k
    by_cases hk : k = i
    · rwa [hk]
    by_cases ht : k = j
    · rwa [ht]
    exact he _ (mem_others.mpr ⟨hk,ht⟩)
  · exact Or.inr ⟨hi,hj⟩
  · exact (hne (σ.injective (hi.trans hj.symm))).elim

theorem Pins.kill (h : Pins i j σ x) (hσ : ∀ r ∈ others i j, σ r ≠ r)
    {w : Profile ι ℝ} (hw : ∀ r ∈ others i j, diffRow (thresholds base r) x w = 0)
    (k : ι) (hi : k ≠ σ i) (hj : k ≠ σ j) : w k = 0 := by
  obtain ⟨r,rfl⟩ := σ.surjective k
  have hr : r ∈ others i j := mem_others.mpr ⟨σ.injective.ne_iff.mp hi,σ.injective.ne_iff.mp hj⟩
  exact (h.diff hr (hσ _ hr) w).mp (hw r hr)

end Switch

end NashFacets
