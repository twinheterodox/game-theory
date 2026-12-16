module

public import NashFacets.Completion

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


variable {σ : Equiv.Perm ι}

def endValue (b : Bool) : ℝ := if b then 9/10 else 1/10

theorem facet_solution (hne : i ≠ j) (h : Opposed (others i j) d e)
    (hσ : FacetPerm j σ) (b : Bool) :
    ∃ y, Pins i j σ y ∧ y j = action b ∧
      (∀ k, k ≠ j → valid (y k)) ∧ gate (others i j) j d y = 0 ∧
      slope (gate (others i j) j d) y (σ i) ≠ 0 ∧ test (some b) (y j) (gate (others i j) i e y) := by
  let S := others i j
  let u := σ i
  have hu : u ∈ S := mem_others.mpr ⟨(hσ i).not.mpr hne,hσ.ne hne⟩
  have hui : u ≠ i := (hσ i).not.mpr hne
  have huj : u ≠ j := hσ.ne hne
  let y := update (update (pin base σ) j (action b)) u (endValue b)
  have hstay (k : ι) (h₁ : k ≠ u) (h₂ : k ≠ j) : y k = pin base σ k := by simp [y,h₁,h₂]
  have hyu : y u = endValue b := update_self ..
  have hyj : y j = action b := by simp [y,Ne.symm huj]
  have hi : valid (y i) := by rw [hstay _ (Ne.symm hui) hne]; exact base_internal _
  have ht : free (endValue b) := by cases b;exact low_free;exact high_free
  have hall : AllBand (S.erase u) y := by
    intro k hk
    have he := mem_erase.mp hk
    rw [hstay _ he.1 (mem_others.mp he.2).2]
    exact base_range _
  have hp := hall.p
  have hr := hall.r
  have he₁ : P S y = (endValue b-1/10)*P (S.erase u) y := by
    have hh := P_step hu y (y u)
    rwa [update_eq_self,hyu] at hh
  have he₂ : R S y = (9/10-endValue b)*R (S.erase u) y := by
    have hh := R_step hu y (y u)
    rwa [update_eq_self,hyu] at hh
  have hd := h.left.pos
  have he := h.symm.left.pos
  refine ⟨y,⟨?_,?_,?_⟩,hyj,?_,?_,?_,?_⟩
  · intro r hr'
    rw [hstay _ (σ.injective.ne (mem_others.mp hr').1) (hσ.ne (mem_others.mp hr').2),pin_move]
  · change ¬ band (y u)
    rw [hyu]; exact ht.2
  · rw [hσ.fix,hyj]
    cases b <;> norm_num [band,action]
  · intro k hk
    by_cases hk' : k = u
    · rw [hk',hyu]; exact ht.1
    · rw [hstay _ hk' hk]; exact base_internal _
  · change gate S j d y = 0
    rw [gate,hyj,he₁,he₂]
    cases b <;> norm_num [endValue,action]
  · rw [gate_slope hu (not_right i j),hyj]
    cases b <;> simp only [action,Bool.false_eq_true,ite_true,ite_false,mul_one,mul_zero,
      sub_self,sub_zero,zero_mul,one_mul,zero_add,add_zero]
    · exact hp.ne'
    · exact (mul_pos hd hr).ne'
  · change test (some b) (y j) (gate S i e y)
    rw [gate,he₁,he₂]
    have h₁ := hi.1
    have h₂ : 0 < 1 - y i := sub_pos.mpr hi.2
    cases b <;> norm_num [test,endValue] <;> positivity

theorem diff_one (F : Profile ι ℝ → ℝ) (x w : Profile ι ℝ)
    (hw : ∀ k, k ≠ u → w k = 0) : diffRow F x w = slope F x u * w u := by
  rw [diffRow,sum_eq_single u]
  · intro k _ hk; rw [hw k hk,mul_zero]
  · simp

end Switch

end NashFacets
