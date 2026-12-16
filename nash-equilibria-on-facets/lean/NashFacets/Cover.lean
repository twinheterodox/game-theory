module

public import NashFacets.Adjugate

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {I : Type} [Fintype I] [Nonempty I]

def denom (x : I → Profile ι ℂ) (j : ι) (b : Bool) : RingP ι :=
  if b then ∏ a, diff (x a) j else X (j,false)

def vertex {R : Type} [CommRing R] (d : ι → Bool → R) (v : ι → Bool) : R :=
  ∏ j, d j (v j)

def finitePatch (v : ι → Bool) : Prop := ∀ j, v j = false

structure Maximal (p : ι → RingP ι) (x : I → Profile ι ℂ) : Prop where
  degree : InDegrees p
  inj : Injective x
  nz : ∀ a j, x a j ≠ 0
  reg : ∀ a, Simple (base p) (x a)
  count : capacity (@opp ι _ _) = Nat.card I

variable {x : I → Profile ι ℂ} {p : ι → RingP ι}

theorem Maximal.classify (h : Maximal p x) {v : ι → Bool} {y : PairPoint ι}
    (hy : ∀ i, eval y (p i) = 0) (he : eval y (vertex (denom x) v) ≠ 0) :
    finitePatch v ∧ ∃ a u, (∀ j, u j ≠ 0) ∧ y = ray u (x a) := by
  rw [vertex,map_prod] at he
  have hd (j : ι) := prod_ne_zero_iff.mp he j (mem_univ j)
  have hn (j : ι) : ∃ b : Bool, y (j,b) ≠ 0 := by
    by_contra! hh
    apply hd j
    cases h' : v j
    · simp [denom,hh]
    · obtain ⟨a⟩ := ‹Nonempty I›
      simp only [denom,ite_true,map_prod]
      exact prod_eq_zero (mem_univ a) (by simp [diff,hh])
  obtain ⟨a,ha⟩ := projective_exhaust h.degree h.inj h.nz h.reg h.count hy hn
  have hv : finitePatch v := by
    intro j
    cases hj : v j
    · rfl
    · exfalso
      apply hd j
      simp only [hj,denom,ite_true,map_prod]
      exact prod_eq_zero (mem_univ a) (by simp [diff,ha,mul_comm])
  refine ⟨hv,a,fun j => y (j,false),?_,?_⟩
  · intro j
    simpa [denom,hv j] using hd j
  · funext ⟨j,b⟩
    cases b <;> simp [ray,front,point,ha]

theorem Maximal.local_unit (h : Maximal p x) {v : ι → Bool} (hv : ¬finitePatch v) :
    ∃ n : ℕ, vertex (denom x) v ^ n ∈ rowsIdeal p := by
  apply power_mem
  intro y hy
  by_contra hn
  exact hv (h.classify (fun i => hy _ (Ideal.subset_span (Set.mem_range_self i))) hn).1

theorem Maximal.local_target (h : Maximal p x) {i : ι} {r : RingP ι} (hr : Form (D i) r)
    (hz : ∀ a, eval (front (x a)) r = 0) (v : ι → Bool) :
    ∃ n : ℕ, vertex (denom x) v ^ n * r ∈ rowsIdeal p := by
  apply power_mem (force (rowsIdeal p) r)
  intro y hy
  by_contra hn
  obtain ⟨_,a,u,hu,rfl⟩ := h.classify (fun i => hy _ (forced_row p r i)) hn
  obtain ⟨b,hb,hne⟩ := simple_certificate h.degree (h.reg a) hr (hz a) hu
  exact hne (hy b hb)

omit [Fintype ι] [DecidableEq ι] [Nonempty I] in
theorem denom_remainder (x : I → Profile ι ℂ) (j : ι) :
    ∃ w : RingP ι, X (j,true)^Fintype.card I = w * denom x j false + denom x j true := by
  have aux (s : Finset I) : ∃ w : RingP ι, X (j,true)^s.card =
      w * X (j,false) + ∏ a ∈ s, diff (x a) j := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨X (j,true) * w + C (x a j) * ∏ b ∈ s, diff (x b) j, ?_⟩
      rw [card_insert_of_notMem ha,pow_succ,hw,prod_insert ha]
      unfold diff
      ring
  simpa [denom] using aux univ

end Recovery

end NashFacets
