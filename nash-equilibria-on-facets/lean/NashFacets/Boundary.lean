module

public import NashFacets.Koszul

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Cube

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]


abbrev Mask (ι : Type) := ι → Bool
abbrev Table (ι V : Type) := Finset ι → Mask ι → V
abbrev Axes (ι R : Type) := ι → Bool → R

variable {V : Type} [AddCommGroup V] [Module R V]


def edge (d : Axes ι R) (i : ι) (f : Mask ι → V) (v : Mask ι) :=
  d i false • f (update v i true) - d i true • f (update v i false)

def delta (d : Axes ι R) (a : Table ι V) (s : Finset ι) (v : Mask ι) : V :=
  ∑ i ∈ s, (sgn s i : R) • edge d i (a (s.erase i)) v

variable (d : Axes ι R)

omit [Fintype ι] in
theorem edge_comm {i j : ι} (h : i ≠ j) (a : Mask ι → V) :
    edge d i (edge d j a) = edge d j (edge d i a) := by
  funext v
  simp only [edge,smul_sub,smul_smul,update_comm h]
  simp only [mul_comm (d i false),mul_comm (d i true)]
  abel

theorem edge_delta (a : Table ι V) (s : Finset ι) (i : ι) (v : Mask ι) :
    edge d i (delta d a s) v =
    ∑ j ∈ s, (sgn s j : R) • edge d i (edge d j (a (s.erase j))) v := by
  unfold delta edge
  simp only [smul_sum,← sum_sub_distrib,smul_sub,smul_smul]
  apply sum_congr rfl
  intro j _
  simp only [← smul_smul]
  repeat rw [smul_comm (d i false) (sgn s j : R)]
  repeat rw [smul_comm (d i true) (sgn s j : R)]

omit [Fintype ι] [CommRing R] [Module R V] in
theorem sum_alt (a : ι → ι → V) (h : ∀ i j, a i j = -a j i) (e : ∀ i, a i i = 0)
    (s : Finset ι) : ∑ i ∈ s, ∑ j ∈ s, a i j = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    simp only [sum_insert hi,e,zero_add]
    rw [sum_add_distrib,ih,add_zero,← sum_add_distrib]
    exact sum_eq_zero fun j _ => by rw [h i j,neg_add_cancel]

theorem delta_delta (a : Table ι V) : delta d (delta d a) = 0 := by
  ext s v
  let b (i j : ι) := if i ∈ s ∧ j ∈ s ∧ i ≠ j then
    ((sgn s i : R) * sgn (s.erase i) j) • edge d i (edge d j (a ((s.erase i).erase j))) v
    else 0
  have hb (i j : ι) : b i j = -b j i := by
    by_cases h : i ∈ s ∧ j ∈ s ∧ i ≠ j
    · have h' : j ∈ s ∧ i ∈ s ∧ j ≠ i := ⟨h.2.1,h.1,h.2.2.symm⟩
      simp only [b,ite_eq_left h,ite_eq_left h']
      rw [sign_exchange s _ h.2.2 (sign_erase h.1 j) (sign_erase h.2.1 i),neg_smul,
        erase_right_comm,edge_comm d h.2.2]
    · have h' : ¬(j ∈ s ∧ i ∈ s ∧ j ≠ i) := fun e => h ⟨e.2.1,e.1,e.2.2.symm⟩
      simp [b,h,h']
  have he (i : ι) : b i i = 0 := by simp [b]
  change (∑ i ∈ s, (sgn s i : R) • edge d i (delta d a (s.erase i)) v) = 0
  rw [← sum_alt b hb he s]
  apply sum_congr rfl
  intro i hi
  rw [edge_delta,smul_sum,← sum_erase_add _ (b i) hi,he,add_zero]
  refine sum_congr rfl fun j hj => ?_
  simp only [b,hi,mem_of_mem_erase hj,Ne.symm (ne_of_mem_erase hj),ne_eq,not_false_eq_true,
    and_self,ite_true,smul_smul]

theorem delta_sub (a b : Table ι V) : delta d (a - b) = delta d a - delta d b := by
  ext s v
  simp only [delta,Pi.sub_apply,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [edge,Pi.sub_apply,smul_sub]
  abel

theorem delta_bd (p : ι → R) (a : Table ι (Chain ι R)) (s : Finset ι) (v : Mask ι) :
    bd p (delta d a s v) = delta d (fun t w => bd p (a t w)) s v := by
  simp only [delta,edge,bd_sum,bd_scale,bd_sub]

end Cube

end NashFacets
