module

public import NashFacets.Pure
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Cube


variable {n : ℕ}

def peel (n : ℕ) (a : ι × Bool) : RingP ι →+ RingP ι where
  toFun p := p.divMonomial (Finsupp.single a n)
  map_zero' := zero_divMonomial _
  map_add' p q := add_divMonomial p q _

omit [Fintype ι] [DecidableEq ι] in
theorem peel_coeff (a : ι × Bool) (p : RingP ι) (m : ExpP ι) :
    (peel n a p).coeff m = p.coeff (Finsupp.single a n + m) :=
  coeff_divMonomial _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem peel_mul (a : ι × Bool) (p : RingP ι) : peel n a (X a ^ n * p) = p := by
  rw [X_pow_eq_monomial]
  exact divMonomial_monomial_mul _ _

omit [Fintype ι] in
theorem peel_other {a b : ι × Bool} (h : a ≠ b) (p : RingP ι) :
    peel n a (X b ^ n * p) = X b ^ n * peel n a p := by
  apply MvPolynomial.ext
  intro m
  rw [peel_coeff, X_pow_eq_monomial, coeff_monomial_mul', coeff_monomial_mul',
    peel_coeff]
  simp only [Finsupp.single_le_iff, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (Ne.symm h),zero_add]
  congr 3
  ext j
  by_cases ha : j = a
  · subst j
    simp [Finsupp.single_eq_of_ne h]
  · simp [Finsupp.single_eq_of_ne ha]

omit [Fintype ι] [DecidableEq ι] in
theorem peel_parts (a : ι × Bool) (p : RingP ι) (m : ExpP ι) :
    (X a ^ n * peel n a p).coeff m = if n ≤ m a then p.coeff m else 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul',one_mul,peel_coeff]
  simp only [Finsupp.single_le_iff]
  split
  · rename_i h
    rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr h)]
  · rfl

def Low (n : ℕ) (i : ι) (p : RingP ι) :=
  ∀ m : ExpP ι, p.coeff m ≠ 0 → m (i,true) + m (i,false) < n

omit [Fintype ι] [DecidableEq ι] in
theorem Low.peel_zero {i : ι} {p : RingP ι} (h : Low n i p) (b : Bool) :
    peel n (i,b) p = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [peel_coeff,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  by_contra he
  specialize h _ he
  cases b <;> simp at h <;> omega

omit [Fintype ι] [DecidableEq ι] in
theorem both_parts {i : ι} {p : RingP ι}
    (h : ∀ m : ExpP ι, p.coeff m ≠ 0 → m (i,true) + m (i,false) + 1 = 2*n) :
    X (i,false)^n * peel n (i,false) p + X (i,true)^n * peel n (i,true) p = p := by
  apply MvPolynomial.ext
  intro m
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,peel_parts,peel_parts]
  by_cases hz : p.coeff m = 0
  · simp [hz]
  specialize h m hz
  by_cases hn : n ≤ m (i,false)
  · rw [ite_eq_left hn,ite_eq_right (show ¬ n ≤ m (i,true) by omega),add_zero]
  · rw [ite_eq_right hn,ite_eq_left (show n ≤ m (i,true) by omega),zero_add]

omit [Fintype ι] in
theorem peel_form {a : ι × Bool} {p : RingP ι} {d : ι → ℤ}
    (h : Form (n • wt a + d) p) : Form d (peel n a p) := by
  intro m hm
  rw [peel_coeff] at hm
  have he := h hm
  rw [map_add,Finsupp.weight_single] at he
  exact add_left_cancel he

end Recovery

end NashFacets
