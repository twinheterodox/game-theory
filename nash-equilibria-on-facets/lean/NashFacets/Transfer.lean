module

public import NashFacets.Tower
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Cube

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]


variable {V : Type} [AddCommGroup V] [Module R V]

def act (i : ι) (a b c : R) (s : Finset ι) (f : Mask ι → V) (v : Mask ι) : V :=
  if i ∈ s then (a*c) • f v
  else if v i then b • f (update v i false) + c • f v else a • f v

structure Change (d e : Axes ι R) (i : ι) (a b c : R) : Prop where
  first : e i false = a * d i false
  last : e i true = b * d i false + c * d i true
  other : ∀ j, j ≠ i → e j = d j

variable {d e : Axes ι R} {i : ι} {a b c : R}

omit [Fintype ι] in
theorem Change.edge_act (h : Change d e i a b c) {s : Finset ι} {j : ι} (hj : j ∈ s)
    (f : Mask ι → V) (v : Mask ι) :
    edge e j (act i a b c (s.erase j) f) v = act i a b c s (edge d j f) v := by
  by_cases hji : j = i
  · subst j
    simp only [edge,act,notMem_erase,ite_false,hj,ite_true,update_self,
      Bool.false_eq_true,update_idem,h.first,h.last]
    simp only [smul_add,smul_sub,smul_smul]
    module
  · simp only [edge,act,h.other j hji, show i ∈ s.erase j ↔ i ∈ s by simp [Ne.symm hji],update_of_ne
      (Ne.symm hji), update_comm hji]
    split
    · simp only [smul_sub,smul_smul]
      module
    · split <;> simp only [smul_add,smul_sub,smul_smul] <;> module

theorem Change.delta_act (h : Change d e i a b c) (z : Table ι V) (s : Finset ι)
    (v : Mask ι) :
    delta e (fun t => act i a b c t (z t)) s v = act i a b c s (delta d z s) v := by
  let u (j : ι) := edge d j (z (s.erase j))
  have he : delta e (fun t => act i a b c t (z t)) s v =
      ∑ j ∈ s, (sgn s j : R) • act i a b c s (u j) v :=
    sum_congr rfl fun j hj => congrArg ((sgn s j : R) • ·) (h.edge_act hj _ _)
  rw [he]
  simp only [act,delta,u]
  split
  · rw [smul_sum]
    exact sum_congr rfl fun j _ => smul_comm _ _ _
  · split
    · rw [smul_sum,smul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [smul_add,smul_comm b,smul_comm c]
    · rw [smul_sum]
      exact sum_congr rfl fun j _ => smul_comm _ _ _

theorem Change.aug_act (h : Change d e i a b c) (r : V) (s : Finset ι) (v : Mask ι) :
    aug e r s v = act i a b c s (aug d r s) v := by
  by_cases hs : s = ∅
  · subst s
    let t (w : Mask ι) := ∏ j ∈ univ.erase i, d j (w j)
    have hm : mass e ∅ v = e i (v i) * t v := by
      simp only [mass,notMem_empty,ite_false]
      rw [← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      exact prod_congr rfl fun j hj => by rw [h.other j (ne_of_mem_erase hj)]
    have hn (w) : mass d ∅ w = d i (w i) * t w := by
      simp only [mass,notMem_empty,ite_false]
      exact (mul_prod_erase _ _ (mem_univ i)).symm
    have ht : t (update v i false) = t v :=
      prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
    cases hv : v i <;> simp [aug,act,hm,hn,hv,h.first,h.last,ht,add_mul,add_smul,
      smul_smul,mul_assoc]
  · simp [aug,hs,act]

omit [Fintype ι] in
theorem act_add (s : Finset ι) (f g : Mask ι → V) (v : Mask ι) :
    act i a b c s (f+g) v = act i a b c s f v + act i a b c s g v := by
  simp only [act,Pi.add_apply,smul_add]
  split
  · rfl
  · split <;> abel

theorem Tower.change {p : ι → R} {r : Chain ι R}
    (ht : Tower p d r) (h : Change d e i a b c) : Tower p e r := by
  obtain ⟨z,hz⟩ := ht
  refine ⟨fun s => act i a b c s (z s),fun s v => ?_⟩
  have he : (fun w => bd p (z s w)) = delta d z s + aug d r s := funext (hz s)
  have hl : bd p (act i a b c s (z s) v) =
      act i a b c s (fun w => bd p (z s w)) v := by
    unfold act
    split
    · rw [bd_scale]
    · split <;> simp only [bd_add,bd_scale]
  unfold Coherent
  dsimp only
  rw [hl,h.delta_act,h.aug_act,he,act_add]

theorem Tower.change_all {p : ι → R} {r : Chain ι R}
    (ht : Tower p d r)
    (h : ∀ j, ∃ a b c : R, e j false = a*d j false ∧
      e j true = b*d j false+c*d j true) : Tower p e r := by
  let d' (s : Finset ι) (j : ι) := if j ∈ s then e j else d j
  have aux (s : Finset ι) : Tower p (d' s) r := by
    induction s using Finset.induction_on with
    | empty => simpa [d'] using ht
    | @insert j s hj ih =>
      obtain ⟨a,b,c,h₁,h₂⟩ := h j
      refine ih.change (i := j) (a := a) (b := b) (c := c) ⟨?_,?_,?_⟩
      · simp [d',hj,h₁]
      · simp [d',hj,h₂]
      · intro k hk; simp [d',hk]
  simpa [d'] using aux univ

end Cube

end NashFacets
