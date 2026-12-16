module

public import NashFacets.Canonical
public import NashFacets.Components

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Cube

abbrev Lifted (ι : Type) := Family ι (RingP ι)

def Clear (n : ℕ) (i : ι) (a : Lifted ι) (k : ℕ) :=
  ∀ s : Finset ι, k < s.card → ∀ v (t : Finset ι), t.card = s.card + 1 →
    select n (twist i t) (panel a t) s v = 0

variable {i : ι} {p : ι → RingP ι} {n k : ℕ} {r : RingP ι}
  {a : Lifted ι} {t : Finset ι}

abbrev Record (p : ι → RingP ι) (n : ℕ) (r : RingP ι) (a : Lifted ι) :=
  Represents p (pureAxes ι n) (atom ι r) a

omit [Fintype ι] in
theorem Clear.canon (h : Clear n i a k) : Clear n i (canonical a) k := by
  intro s hs v t ht
  exact h s hs (fill s v) t ht

theorem Clear.closed (h : Clear n i a k) (hp : InDegrees p) (ha : Record p n r a)
    (ht : t.card = k+1) : Closed n k (select n (twist i t) (panel a t)) := by
  intro s hs v
  have hne : s ≠ ∅ := by intro e; simp [e] at hs
  rw [delta_select,delta_panel]
  have he := ha s v
  rw [Coherent,aug,ite_eq_right hne,add_zero] at he
  unfold select panel
  rw [← he,bd_part hp]
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ t
  · simp [cut,hj]
  · rw [cut,ite_eq_right hj,h s (by omega) v (insert j t)
      (by rw [card_insert_of_notMem hj];omega),mul_zero,mul_zero]

omit [Fintype ι] in
theorem flat_canon (d : ι → ℤ) (n : ℕ) (a : Lifted ι) (t : Finset ι) :
    Flat (select n d (panel (canonical a) t)) := by
  intro s v j hj b
  simp only [select,panel,canonical,fill_same hj]

def restrict (k : ℕ) (b : Finset ι → Panels ι) : Lifted ι :=
  fun s v t => if s.card + 1 = k then b t s v else 0

theorem restrict_delta (n : ℕ) (b : Finset ι → Panels ι)
    (s : Finset ι) (v : Mask ι) (t : Finset ι) :
    delta (pureAxes ι n) (restrict k b) s v t =
      if s.card = k then delta (pureAxes ι n) (b t) s v else 0 := by
  simp only [delta,Finset.sum_apply,Pi.smul_apply]
  split
  · rename_i h
    apply sum_congr rfl
    intro j hj
    have ht : (s.erase j).card + 1 = k := by
      rw [card_erase_of_mem hj];have := card_pos.mpr ⟨_,hj⟩;omega
    simp only [edge,Pi.sub_apply,Pi.smul_apply,restrict,ite_eq_left ht]
  · rename_i h
    apply sum_eq_zero
    intro j hj
    have ht : (s.erase j).card + 1 ≠ k := by
      rw [card_erase_of_mem hj];have := card_pos.mpr ⟨_,hj⟩;omega
    simp [edge,restrict,ht]

theorem Clear.lower (h : Clear n i a (k+1)) (hm : 4 ≤ Fintype.card ι)
    (hp : InDegrees p) (ha : Record p n r a) :
    ∃ a', Record p n r a' ∧ Clear n i a' k := by
  have hsol (u : Finset ι) : ∃ y : Panels ι,
      u.card = (k+1)+1 → ∀ s : Finset ι, s.card = k+1 → ∀ v,
        delta (pureAxes ι n) y s v =
          select n (twist i u) (panel (canonical a) u) s v := by
    by_cases hu : u.card = (k+1)+1
    · obtain ⟨y,hy⟩ := twist_exact hm hu (Nat.succ_pos _)
        (select_graded _ _ _) (h.canon.closed hp ha.canonical' hu) (flat_canon _ _ _ _)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0,fun he => (hu he).elim⟩
  choose b hb using hsol
  refine ⟨_,ha.canonical'.correct' (restrict (k+1) b),?_⟩
  intro s hs v t ht
  have he : restrict (k+1) b s v = 0 := by
    funext j
    simp [restrict,show s.card ≠ k by omega]
  have hh : (vertical p (restrict (k+1) b) s v) = 0 := by rw [vertical,he,bd_zero]
  unfold select panel correct
  simp only [Pi.sub_apply,hh,Pi.zero_apply,sub_zero,restrict_delta,map_sub]
  split
  · rename_i hc
    rw [hb t (by omega) s hc v,part_self (select_graded _ _ _ s v)]
    exact sub_self _
  · rw [map_zero,sub_zero]
    exact h.canon s (by omega) v t ht

theorem cleared (hm : 4 ≤ Fintype.card ι) (hp : InDegrees p)
    (ht : Tower p (pureAxes ι n) (atom ι r)) (i : ι) :
    ∃ a, Record p n r a ∧ Clear n i a 0 := by
  have he (k : ℕ) (hk : k ≤ Fintype.card ι) : ∃ a, Record p n r a ∧ Clear n i a k := by
    induction hk using Nat.decreasingInduction with
    | self =>
      obtain ⟨u,hu⟩ := ht
      exact ⟨u,hu,fun s hs => (not_lt.mpr (card_le_univ s) hs).elim⟩
    | of_succ k _ ih =>
      obtain ⟨u,hu,hc⟩ := ih
      exact hc.lower hm hp hu
  exact he 0 (Nat.zero_le _)

end Recovery

end NashFacets
