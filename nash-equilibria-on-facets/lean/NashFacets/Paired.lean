module

public import NashFacets.Exhaust
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev RingP (ι : Type) := MvPolynomial (ι × Bool) ℂ
abbrev ExpP (ι : Type) := ι × Bool →₀ ℕ
abbrev PairPoint (ι : Type) := ι × Bool → ℂ

def wt (a : ι × Bool) : ι → ℤ := Pi.single a.1 1

abbrev Form (d : ι → ℤ) (p : RingP ι) := IsWeightedHomogeneous wt p d

def D (i : ι) : ι → ℤ := fun j => if j = i then 0 else 1

def coord (j : ι) (b : Bool) : RingP ι := X (j,b)

def point (T : ι → Bool) (x : Profile ι ℂ) : PairPoint ι :=
  fun a => if a.2 = T a.1 then 1 else x a.1

def chart (T : ι → Bool) (p : RingP ι) (x : Profile ι ℂ) := eval (point T x) p

def system (T : ι → Bool) (p : ι → RingP ι) : System ι ℂ := fun i => chart T (p i)

theorem wt_pair (m : ExpP ι) (j : ι) : Finsupp.weight wt m j =
    (m (j,true) : ℤ) + m (j,false) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_add_distrib,wt, Pi.single_apply]

omit [DecidableEq ι] in
theorem eval_pairs (m : ExpP ι) (c : ℂ) (y : PairPoint ι) :
    eval y (monomial m c) = c * ∏ i, (y (i,true)^m (i,true)*y (i,false)^m (i,false)) := by
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]

theorem scale {i : ι} {p : RingP ι} (hp : Form (D i) p) (z : PairPoint ι)
    (u : Profile ι ℂ) :
    eval (fun a => u a.1 * z a) p = (∏ j ∈ opp i, u j) * eval z p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ h k => rw [map_add, map_add,h,k,mul_add]
  | monomial m c hm =>
    rw [eval_pairs,eval_pairs]
    have h : ∀ j, (u j * z (j,true))^m (j,true) * (u j * z (j,false))^m (j,false) =
        (if j = i then 1 else u j) * (z (j,true)^m (j,true)*z (j,false)^m (j,false)) := by
      intro j
      have hd := wt_pair m j
      rw [hm,D] at hd
      rw [mul_pow,mul_pow, mul_mul_mul_comm, ← pow_add]
      by_cases he : j = i
      · rw [ite_eq_left he] at hd ⊢
        rw [show m (j,true)+m (j,false) = 0 by omega,pow_zero]
      · rw [ite_eq_right he] at hd ⊢
        rw [show m (j,true)+m (j,false) = 1 by omega,pow_one]
    simp only [h,prod_mul_distrib]
    have hu : (∏ j, if j = i then 1 else u j) = ∏ j ∈ opp i, u j := by
      rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl,mul_one]
      exact prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)
    rw [hu]
    ring

omit [DecidableEq ι] in
theorem eval_one (m : ExpP ι) (c : ℂ) (T : ι → Bool) (x : Profile ι ℂ) :
    chart T (monomial m c) x = c * ∏ j, x j ^ m (j, !T j) := by
  rw [chart,eval_pairs]
  congr 1
  exact prod_congr rfl fun j _ => by cases e : T j <;> simp [point,e]


theorem chart_fits {i : ι} {p : RingP ι} (hp : Form (D i) p) (T : ι → Bool) :
    Fits (opp i) (chart T p) := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
    refine ⟨fun _ _ => ?_,fun _ _ _ _ => ?_⟩ <;> simp [chart]
  | add p q _ _ h k =>
    have he (x) : chart T (p+q) x = chart T p x + chart T q x := map_add _ _ _
    constructor
    · intro x j
      simp only [he]
      rw [h.1 x j,k.1 x j]
      ring
    · intro j hj x v
      rw [he,he,h.2 j hj,k.2 j hj]
  | monomial m c hm =>
    let d (j : ι) := m (j,!T j)
    have hd (j : ι) : d j ≤ 1 ∧ (j = i → d j = 0) := by
      have ht := wt_pair m j
      rw [hm,D] at ht
      unfold d
      cases T j <;> by_cases hj : j = i <;> simp [hj] at ht ⊢ <;> omega
    have hu (x : Profile ι ℂ) (j : ι) (t : ℂ) :
        chart T (monomial m c) (update x j t) =
        c * ((∏ k ∈ univ.erase j, x k ^ d k) * t ^ d j) := by
      rw [eval_one, ← prod_erase_mul _ _ (mem_univ j), update_self]
      congr 2
      exact prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
    constructor
    · intro x j
      have ht := hu x j (x j)
      rw [update_eq_self] at ht
      rw [ht,hu,hu]
      have hd' := (hd j).1
      interval_cases d j <;> ring
    · intro j hj x t
      have hji : j = i := by simpa [opp] using hj
      have ht := hu x j (x j)
      rw [update_eq_self] at ht
      rw [ht,hu,(hd j).2 hji,pow_zero,pow_zero]

def InDegrees (p : ι → RingP ι) := ∀ i, Form (D i) (p i)

theorem InDegrees.fits {p : ι → RingP ι} (hp : InDegrees p) (T : ι → Bool) :
    Along opp (system T p) := fun i => chart_fits (hp i) T

end Recovery

end NashFacets
