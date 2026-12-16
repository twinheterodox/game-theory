module

public import NashFacets.Threshold

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {b : ι → ℝ}

def Internal (b : ι → ℝ) := ∀ i, b i ∈ Set.Ioo (0:ℝ) 1

theorem pin_interior (hi : Injective b) (hb : Internal b) : Full inside (thresholds b) := by
  refine full_iff_enumerate.mpr ⟨fun σ => pin b σ.val,
    (pin_inj hi).comp Subtype.val_injective,fun σ => ?_⟩
  exact ⟨pin_simple (s := inside) (b := b) σ.property hi,fun i => hb (σ.val.symm i)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Internal.ne (hb : Internal b) (i : ι) (a : Bool) : b i ≠ action a := by
  cases a
  · exact (hb i).1.ne'
  · exact (hb i).2.ne

omit [Fintype ι] in
theorem pin_change (hi : Injective b) (hb : Internal b) (i : ι) (a : Bool) :
    Injective (chosen b (facet i a)) := by
  intro j k he
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [chosen,facet,hj,hk,hi.eq_iff,hb.ne,Ne.symm (hb.ne _ _)] at he ⊢
  exact he

theorem pinned_value {i : ι} {σ : Equiv.Perm ι} (h : FacetPerm i σ) (a : Bool) (b : ι → ℝ) :
    thresholds b i (pin (chosen b (facet i a)) σ) = thresholds b i b := by
  symm
  apply prod_bij (fun j _ => σ j)
  · exact fun j hj => mem_erase.mpr ⟨h.ne (mem_erase.mp hj).1,mem_univ _⟩
  · exact fun _ _ _ _ e => σ.injective e
  · intro j hj
    obtain ⟨k,rfl⟩ := σ.surjective j
    exact ⟨k,mem_erase.mpr ⟨fun he => (mem_erase.mp hj).1 ((congrArg σ he).trans h.fix),
      mem_univ _⟩,rfl⟩
  · intro j hj
    simp [chosen,facet,(mem_erase.mp hj).1]

theorem pin_facet (hi : Injective b) (hb : Internal b) (i : ι) :
    ∃ a, Full (facet i a) (thresholds b) := by
  have hn : thresholds b i b ≠ 0 := prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1)
  have ht : ∃ a, test (some a) 0 (thresholds b i b) := by
    rcases hn.lt_or_gt with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨a,ha⟩ := ht
  have hu := pin_change hi hb i a
  refine ⟨a,full_iff_enumerate.mpr ⟨fun σ => pin (chosen b (facet i a)) σ.val,
    (pin_inj hu).comp Subtype.val_injective,fun σ => ⟨pin_simple σ.property hu,?_⟩⟩⟩
  have hp := facet_perm.mp σ.property
  intro j
  by_cases he : j = i
  · subst j
    rw [pinned_value hp]
    cases a <;> simpa [test,facet] using ha
  · have hk : σ.val.symm j ≠ i := by
      intro e
      exact he (((σ.val.symm_apply_eq).mp e).trans hp.fix)
    simpa [test,pin,facet,chosen,he,hk,Set.mem_Ioo] using hb (σ.val.symm j)

theorem product_lower (hi : Injective b) (hb : Internal b) :
    numDerangements (Fintype.card ι) + Fintype.card ι * numDerangements (Fintype.card ι - 1) ≤
      total univ (thresholds b) := by
  have he := (pin_interior hi hb).count_eq (thresholds_fit b)
  rw [mixers_inside,card_univ] at he
  have hs (i : ι) (_ : i ∈ univ) : numDerangements (Fintype.card ι - 1) ≤ sides i (thresholds b) := by
    obtain ⟨a,ha⟩ := pin_facet hi hb i
    have hh := ha.count_eq (thresholds_fit b)
    rw [facet_size] at hh
    unfold sides
    cases a <;> omega
  rw [total,he]
  exact Nat.add_le_add_left (by simpa using sum_le_sum hs) _

end NashFacets
