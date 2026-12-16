module

public import NashFacets.PanelDegree

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Cube

variable {n k : ℕ} {i : ι} {s : Finset ι} {z : Panels ι} {d : ι → ℤ}

theorem exact_negative (hz : Graded n d z) (hc : Closed n k z) (hd : ∀ i, d i < 0)
    (hk : k < Fintype.card ι) : Exact n k z := by
  let D' := pureAxes ι n
  have aux (t : Finset ι) : ∃ y : Panels ι, Graded n d y ∧
      ∀ s : Finset ι, s.card = k → ∀ j ∈ t, j ∉ s → ∀ v, (z - delta D' y) s v = 0 := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0,fun _ _ => isWeightedHomogeneous_zero _ _ _,?_⟩
      simp
    | @insert i t hi ih =>
      obtain ⟨y,hy,he⟩ := ih
      let u := z - delta D' y
      have hu : Graded n d u := fun a b => (hz a b).sub (hy.delta' a b)
      have hcu : Closed n k u := by
        intro a ha b
        unfold u D'
        rw [delta_sub,delta_delta,sub_zero,hc _ ha]
      let w := shrink n i u
      have hw : Graded n d w := hu.shrink' i
      refine ⟨y - (-w),?_,?_⟩
      · exact fun a b => (hy a b).sub (hw a b).neg
      intro a ha j hj hj' v
      have hneg : delta D' (-w) = -delta D' w := by
        have h0 : delta D' (0 : Panels ι) = 0 := by ext; simp [delta,edge]
        simpa only [zero_sub,h0] using delta_sub D' (0 : Panels ι) w
      rw [delta_sub,hneg,sub_neg_eq_add,← sub_sub,Pi.sub_apply,Pi.sub_apply]
      rcases mem_insert.mp hj with rfl|hjt
      · exact sub_eq_zero.mpr (off_axis u a hj' v (hcu _ (by rw [card_insert_of_notMem hj',ha]) v)
          (hu.low (hd _) hj')).symm
      · have hji : j ≠ i := fun e => hi (e ▸ hjt)
        have h0 : delta D' w a v = 0 :=
          shrink_zero u a hji hj' v fun b hb => he b (hb.trans ha) j hjt
        rw [h0,sub_zero]
        exact he _ ha j hjt hj' v
  obtain ⟨y,_,hy⟩ := aux univ
  refine ⟨y,fun a ha v => ?_⟩
  have hm : ¬(univ : Finset ι) ⊆ a := fun h => by
    have h' := card_le_card h
    rw [card_univ,ha] at h'
    omega
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hm
  exact (sub_eq_zero.mp (hy a ha j hj hj' v)).symm

def twist (i : ι) (t : Finset ι) : ι → ℤ := D i - ∑ j ∈ t, D j

omit [Fintype ι] in
theorem twist_apply (i : ι) (t : Finset ι) (j : ι) :
    twist i t j = 1 - (t.card : ℤ) - (if j = i then 1 else 0) + (if j ∈ t then 1 else 0) := by
  have he (k : ι) : D k j = 1 - (if j = k then 1 else 0) := by
    by_cases h : j = k <;> simp [D,h]
  simp only [twist,Pi.sub_apply,Finset.sum_apply,he,sum_sub_distrib]
  simp
  ring

theorem twist_exact (hm : 4 ≤ Fintype.card ι) {t : Finset ι} (ht : t.card = k+1)
    (hk : 0 < k) (hz : Graded n (twist i t) z) (hc : Closed n k z) (hf : Flat z) :
    Exact n k z := by
  by_cases h1 : k = 1
  · by_cases hi : i ∈ t
    · apply exact_minus_one hz hc hf (i := i)
      simp [twist_apply,ht,h1,hi]
    · have hn : ¬ (univ : Finset ι) ⊆ insert i t := by
        intro h
        have h' := card_le_card h
        rw [card_univ,card_insert_of_notMem hi] at h'
        omega
      obtain ⟨j,_,hj⟩ := not_subset.mp hn
      simp only [mem_insert,not_or] at hj
      apply exact_minus_one hz hc hf (i := j)
      simp [twist_apply,ht,h1,hj.1,hj.2]
  by_cases h2 : k = 2
  · have hn : ¬ t ⊆ {i} := by
      intro h
      have h' := card_le_card h
      rw [card_singleton] at h'
      omega
    obtain ⟨j,hj,hji⟩ := not_subset.mp hn
    rw [mem_singleton] at hji
    apply exact_minus_one hz hc hf (i := j)
    simp [twist_apply,ht,h2,hj,hji]
  · apply exact_negative hz hc
    · intro j
      rw [twist_apply]
      split_ifs <;> omega
    · have := card_le_univ t
      omega

end Recovery

end NashFacets
