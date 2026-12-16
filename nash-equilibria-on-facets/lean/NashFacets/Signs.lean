module

public import NashFacets.Rows

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Cube

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]


abbrev Chain (ι R : Type) := Finset ι → R

def sgn (s : Finset ι) (i : ι) : R :=
  (-1) ^ (s.filter (fun j => (Fintype.equivFin ι) j < (Fintype.equivFin ι) i)).card

omit [DecidableEq ι] in
theorem sign_sq (s : Finset ι) (i : ι) : sgn s i * sgn s i = (1 : R) := by
  unfold sgn
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem sign_insert {s : Finset ι} {j : ι} (hj : j ∉ s) (i : ι) :
    sgn (insert j s) i = if (Fintype.equivFin ι) j < (Fintype.equivFin ι) i
      then -(sgn s i : R) else sgn s i := by
  unfold sgn
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hj]),pow_succ,mul_neg_one]
  · rfl

theorem sign_erase {s : Finset ι} {j : ι} (hj : j ∈ s) (i : ι) :
    sgn (s.erase j) i = if (Fintype.equivFin ι) j < (Fintype.equivFin ι) i
      then -(sgn s i : R) else sgn s i := by
  have h := sign_insert (R := R) (notMem_erase j s) i
  rw [insert_erase hj] at h
  split at h <;> simp [*]

omit [DecidableEq ι] in
theorem sign_exchange (s t : Finset ι) {i j : ι} (h : i ≠ j)
    (h₁ : (sgn t j : R) = if (Fintype.equivFin ι) i < (Fintype.equivFin ι) j
      then -(sgn s j : R) else sgn s j)
    {u : Finset ι} (h₂ : (sgn u i : R) = if (Fintype.equivFin ι) j < (Fintype.equivFin ι) i
      then -(sgn s i : R) else sgn s i) :
    sgn s i * sgn t j = -((sgn s j : R) * sgn u i) := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin ι).injective.ne h) with h' | h'
  · rw [h₁, h₂, ite_eq_left h', ite_eq_right (not_lt.mpr h'.le)]
    ring
  · rw [h₁, h₂, ite_eq_right (not_lt.mpr h'.le), ite_eq_left h']
    ring

def cut (i : ι) (x : Chain ι R) (s : Finset ι) :=
  if i ∈ s then 0 else sgn s i * x (insert i s)

def put (i : ι) (x : Chain ι R) (s : Finset ι) :=
  if i ∈ s then sgn s i * x (s.erase i) else 0

theorem cut_cut (x : Chain ι R) (s : Finset ι) (i j : ι) :
    cut i (cut j x) s = -cut j (cut i x) s := by
  by_cases hij : i = j
  · subst j; simp [cut]
  by_cases hi : i ∈ s
  · simp [cut,hi]
  by_cases hj : j ∈ s
  · simp [cut,hj]
  simp [cut,hi,hj,hij,Ne.symm hij]
  rw [← mul_assoc,← mul_assoc,sign_exchange s _ hij (sign_insert hi j) (sign_insert hj i),
    insert_comm,neg_mul]

theorem put_put (x : Chain ι R) (s : Finset ι) (i j : ι) :
    put i (put j x) s = -put j (put i x) s := by
  by_cases hij : i = j
  · subst j; simp [put]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [put,hi,hj,hij,(Ne.symm hij)]
      rw [← mul_assoc,← mul_assoc,sign_exchange s _ hij (sign_erase hi j) (sign_erase hj i),
        erase_right_comm,neg_mul]
    · simp [put,hj]
  · simp [put,hi]

theorem cut_put (x : Chain ι R) (s : Finset ι) (i j : ι) :
    cut i (put j x) s + put j (cut i x) s = if i = j then x s else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ s
    · simp [put,cut,hi,sign_erase hi,← mul_assoc,sign_sq]
    · simp [put,cut,hi,sign_insert hi,← mul_assoc,sign_sq]
  rw [ite_eq_right hij]
  by_cases hi : i ∈ s
  · simp [put,cut,hi,hij]
  by_cases hj : j ∈ s
  · simp [put,cut,hi,hj,hij,(Ne.symm hij)]
    rw [← mul_assoc,← mul_assoc,sign_exchange s _ hij (sign_insert hi j) (sign_erase hj i),
      erase_insert_of_ne hij,neg_mul,neg_add_cancel]
  · simp [put,cut,hj,(Ne.symm hij)]

end Cube

end NashFacets
