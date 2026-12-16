module

public import NashFacets.Pins

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


variable {σ : Equiv.Perm ι} {y : Profile ι ℝ}

theorem solve (hne : i ≠ j) (hs : 0 < (others i j).card)
    (h : Opposed (others i j) d e) (hσ : FreePerm σ) :
    ∃ y, Completion (others i j) i j (σ i) (σ j) d e (pin base σ) y := by
  have hb (k : ι) : band (pin base σ k) := base_range _
  have hall (T : Finset ι) : AllBand T (pin base σ) := fun k _ => hb k
  have hi := not_left i j
  have hj := not_right i j
  by_cases h₁ : σ i = j
  · rw [h₁]
    by_cases h₂ : σ j = i
    · rw [h₂]
      exact both_switches hi hj hne hs h (hall _)
    · obtain ⟨y,hy⟩ := mixed_switches hj hi hne.symm hs (mem_others.mpr ⟨h₂,hσ _⟩)
        h.symm (hall _) (hb i)
      exact ⟨y,hy.swap hj⟩
  · have hu := mem_others.mpr ⟨hσ i,h₁⟩
    by_cases h₂ : σ j = i
    · rw [h₂]
      exact mixed_switches hi hj hne hs hu h (hall _) (hb j)
    · exact both_ordinary hi hj hs hu (mem_others.mpr ⟨h₂,hσ _⟩)
        (σ.injective.ne hne) h (hall _) (hb i) (hb j)

theorem Completion.pins
    (h : Completion (others i j) i j (σ i) (σ j) d e (pin base σ) y) :
    Pins i j σ y := by
  refine ⟨fun r hr => ?_,h.first.2,h.second.2⟩
  obtain ⟨h₁,h₂⟩ := mem_others.mp hr
  rw [h.stay _ (σ.injective.ne h₁) (σ.injective.ne h₂),pin_move]

theorem diff_two (F : Profile ι ℝ → ℝ) (x w : Profile ι ℝ) (huv : u ≠ v)
    (hw : ∀ k, k ≠ u → k ≠ v → w k = 0) :
    diffRow F x w = slope F x u * w u + slope F x v * w v := by
  rw [diffRow,← sum_subset (subset_univ ({u,v} : Finset ι)) (by
    intro k _ hk
    simp at hk
    rw [hw k hk.1 hk.2,mul_zero]),sum_pair huv]

theorem rankTwo.kernel {F G : Profile ι ℝ → ℝ} {w : Profile ι ℝ} (hr : rankTwo F G x u v)
    (huv : u ≠ v) (hw : ∀ k, k ≠ u → k ≠ v → w k = 0)
    (hf : diffRow F x w = 0) (hg : diffRow G x w = 0) : w = 0 := by
  rw [diff_two _ _ _ huv hw] at hf hg
  have hn := sub_ne_zero.mpr hr
  have he₁ : w u = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination slope G x v * hf - slope F x v * hg
  have he₂ : w v = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination slope F x u * hg - slope G x u * hf
  funext k
  by_cases hk : k = u
  · rw [hk];exact he₁
  by_cases h' : k = v
  · rw [h'];exact he₂
  exact hw _ hk h'

theorem Completion.regular (h : Completion (others i j) i j (σ i) (σ j) d e (pin base σ) y)
    (hne : i ≠ j) (hσ : FreePerm σ) : Regular inside (dual i j d e) y := by
  refine ⟨simple_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro r
    rw [eq_inside]
    by_cases h₁ : r = i
    · rw [h₁,dual_first]; exact h.row1
    by_cases h₂ : r = j
    · rw [h₂,dual_last hne]; exact h.row2
    have hr := mem_others.mpr ⟨h₁,h₂⟩
    rw [dual_normal hr]
    exact h.pins.zero hr (hσ r)
  · intro w hw
    rw [eq_inside] at hw
    apply h.rank.kernel (σ.injective.ne hne)
    · apply h.pins.kill (fun r _ => hσ r)
      intro r hr
      rw [← dual_normal hr d e]
      exact hw _
    · rw [← dual_first i j d e]; exact hw _
    · rw [← dual_last hne d e]; exact hw _
  · intro k
    change valid (y k)
    obtain ⟨r,rfl⟩ := σ.surjective k
    by_cases h₁ : r = i
    · rw [h₁]; exact h.first.1
    by_cases h₂ : r = j
    · rw [h₂]; exact h.second.1
    rw [h.pins.set _ (mem_others.mpr ⟨h₁,h₂⟩)]
    exact base_internal _

theorem dual_interior (hne : i ≠ j) (hs : 0 < (others i j).card)
    (h : Opposed (others i j) d e) : Full inside (dual i j d e) := by
  choose p hp using fun σ : Matchings (allowed inside) =>
    solve hne hs h (inside_perm.mp σ.property)
  refine full_iff_enumerate.mpr ⟨p,?_,fun σ => (hp σ).regular hne (inside_perm.mp σ.property)⟩
  intro σ τ he
  have ha := hp σ
  have hb := hp τ
  rw [he] at ha
  rcases ha.pins.classify hb.pins hne with hu|⟨hu,hv⟩
  · exact Subtype.ext hu
  · have hσ := inside_perm.mp σ.property
    have hτ := inside_perm.mp τ.property
    have h₁ : σ.val i ∈ others i j := mem_others.mpr ⟨hσ i,hu.trans_ne (hτ j)⟩
    have h₂ : σ.val j ∈ others i j := mem_others.mpr ⟨hv.trans_ne (hτ i),hσ j⟩
    have ho := (ha.order h₁ h₂).1
    rw [hu] at ho h₁
    rw [hv] at h₂
    exact (ho (hb.order h₂ h₁).2).elim

end Switch

end NashFacets
