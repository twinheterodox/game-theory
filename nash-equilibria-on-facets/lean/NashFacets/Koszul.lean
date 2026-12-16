module

public import NashFacets.Signs

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Cube

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]


def bd (p : ι → R) (x : Chain ι R) (s : Finset ι) := ∑ i, p i * cut i x s

def cone (q : ι → R) (x : Chain ι R) (s : Finset ι) := ∑ i, q i * put i x s

variable (p q : ι → R) (x y : Chain ι R)

theorem bd_sub : bd p (x - y) = bd p x - bd p y := by
  ext s
  simp only [bd,Pi.sub_apply,← sum_sub_distrib,cut]
  exact sum_congr rfl fun i _ => by split <;> ring

theorem bd_add : bd p (x + y) = bd p x + bd p y := by
  ext s
  simp only [bd,Pi.add_apply,← sum_add_distrib,cut]
  exact sum_congr rfl fun i _ => by split <;> ring

@[simp] theorem bd_zero : bd p 0 = 0 := by ext; simp [bd,cut]
@[simp] theorem cone_zero : cone p 0 = 0 := by ext; simp [cone,put]

theorem bd_scale (a : R) : bd p (a • x) = a • bd p x := by
  ext s
  simp only [bd,cut,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by split <;> ring

theorem bd_sum {α : Type} (t : Finset α) (v : α → Chain ι R) :
    bd p (∑ i ∈ t, v i) = ∑ i ∈ t, bd p (v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [sum_insert ha,sum_insert ha,bd_add,ih]

private theorem cut_bd (s : Finset ι) (i : ι) :
    cut i (bd p x) s = ∑ j, p j * cut i (cut j x) s := by
  by_cases h : i ∈ s
  · simp [cut,h]
  simp only [cut,h,ite_false,bd,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem bd_bd : bd p (bd p x) = 0 := by
  ext s
  change (∑ i, p i * cut i (bd p x) s) = 0
  simp only [cut_bd,mul_sum]
  let g (i j : ι) := p i * (p j * cut i (cut j x) s)
  have hpair (i j : ι) : g i j = -g j i := by
    unfold g
    rw [cut_cut]
    ring
  have hdiag (i : ι) : g i i = 0 := by simp [g,cut]
  have hh (t : Finset ι) : ∑ i ∈ t, ∑ j ∈ t, g i j = 0 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [sum_insert hi]
      simp only [sum_insert hi,hdiag,zero_add]
      rw [sum_add_distrib,ih,add_zero,← sum_add_distrib]
      exact sum_eq_zero fun j _ => by rw [hpair i j,neg_add_cancel]
  exact hh univ

theorem homotopy : bd p (cone q x) + cone q (bd p x) = (∑ i, q i * p i) • x := by
  ext s
  have h₁ (i : ι) : cut i (cone q x) s = ∑ j, q j * cut i (put j x) s := by
    by_cases hi : i ∈ s
    · simp [cut,hi]
    simp only [cut,hi,ite_false,cone,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h₂ (j : ι) : put j (bd p x) s = ∑ i, p i * put j (cut i x) s := by
    by_cases hj : j ∈ s
    · simp only [put,hj,ite_true,bd,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    · simp [put,hj]
  change (∑ i, p i * cut i (cone q x) s) + (∑ j, q j * put j (bd p x) s) =
    (∑ i, q i * p i) * x s
  simp_rw [h₁,h₂,mul_sum]
  rw [sum_comm,← sum_add_distrib,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib, sum_eq_single j]
  · have h := cut_put x s j j
    rw [ite_eq_left rfl] at h
    linear_combination p j * q j * h
  · intro i _ hij
    have h := cut_put x s i j
    rw [ite_eq_right hij] at h
    linear_combination p i * q j * h
  · simp

theorem bd_cone {x : Chain ι R} (hx : bd p x = 0) :
    bd p (cone q x) = (∑ i, q i * p i) • x := by
  simpa only [hx,cone_zero,add_zero] using homotopy p q x

end Cube

end NashFacets
