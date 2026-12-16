module

public import NashFacets.Descend

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Cube
variable {n : ℕ} {i j : ι} {z : Panels ι}

abbrev origin (ι : Type) : Mask ι := fun _ => false

theorem Closed.divides (hz : Closed n 0 z) (j : ι) {m : ExpP ι}
    (hm : (z ∅ (origin ι)).coeff m ≠ 0) : n ≤ m (j,false) := by
  have hw : update (origin ι) j false = origin ι := update_eq_self ..
  have he := hz {j} (by simp) (origin ι)
  simp only [delta,Finset.sum_singleton,edge,pureAxes,erase_singleton,hw,smul_eq_mul] at he
  have hsg : (sgn {j} j : RingP ι) ≠ 0 := by
    intro h
    have hh := sign_sq (R := RingP ι) {j} j
    rw [h,zero_mul] at hh
    exact zero_ne_one hh
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hsg)
  by_contra hn
  let u : ExpP ι := Finsupp.single (j,true) n
  have h := congrArg (fun p : RingP ι => p.coeff (u + m)) ha
  dsimp only [u] at h
  rw [X_pow_eq_monomial,X_pow_eq_monomial,coeff_monomial_mul (s := Finsupp.single (j,true) n),
    coeff_monomial_mul', one_mul] at h
  have hne : ¬ Finsupp.single (j,false) n ≤ Finsupp.single (j,true) n + m := by
    simpa [Finsupp.single_le_iff] using hn
  rw [ite_eq_right hne] at h
  exact hm (by simpa using h.symm)

theorem Closed.vanish (hz : Closed n 0 z) (hg : Graded n (twist i {j}) z) (hj : j ≠ i) :
    z ∅ (origin ι) = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  by_contra he
  have hl := hz.divides i he
  have hb := hg.bound ∅ (origin ι) i he
  simp [degree,twist,D,Ne.symm hj] at hb
  omega

theorem Closed.constant (hz : Closed n 0 z) (hg : Graded n (twist i {i}) z)
    (x : Profile ι ℂ) :
    eval (front x) (z ∅ (origin ι)) = eval (front 0) (z ∅ (origin ι)) := by
  rw [as_sum (z ∅ (origin ι)),map_sum,map_sum]
  refine sum_congr rfl fun m hm => ?_
  have ht (j : ι) : m (j,true) = 0 := by
    have hl := hz.divides j (mem_support_iff.mp hm)
    have hb := hg.bound ∅ (origin ι) j (mem_support_iff.mp hm)
    simp [degree,twist] at hb
    omega
  rw [eval_pairs,eval_pairs]
  simp [ht,front,point]

theorem form_mass (n : ℕ) {r : RingP ι} (hr : Form (D i) r) :
    Form (degree n (twist i ∅) ∅) (mass (pureAxes ι n) ∅ (origin ι) * r) := by
  have he : degree n (twist i ∅) ∅ = (∑ j, n • wt (j,false)) + D i := by
    funext j
    simp [degree,twist,Finset.sum_apply,wt,Pi.single_apply]
  rw [he]
  refine IsWeightedHomogeneous.mul ?_ hr
  simp only [mass,notMem_empty,ite_false,pureAxes,origin]
  exact IsWeightedHomogeneous.prod _ _ _ fun j _ => (isWeightedHomogeneous_X ℂ wt _).pow _

theorem at_vertex {p : ι → RingP ι} {r : RingP ι} {a : Lifted ι}
    (hp : InDegrees p) (ha : Record p n r a) (hr : Form (D i) r) (hc : Clear n i a 0) :
    ∃ c : ℂ, ∀ x, eval (front x) r = c * base p i x := by
  let f (j : ι) := select n (twist i {j}) (panel a {j})
  have hf (j : ι) : Closed n 0 (f j) := hc.closed hp ha (by simp)
  have hg (j : ι) : Graded n (twist i {j}) (f j) := select_graded _ _ _
  have he := ha ∅ (origin ι)
  simp only [Coherent,delta,sum_empty,aug,ite_true,zero_add] at he
  have he' := congrArg (part (degree n (twist i ∅) ∅)) (congrFun he ∅)
  simp only [Pi.smul_apply,atom,ite_true,smul_eq_mul,part_self (form_mass n hr)] at he'
  rw [bd_part hp,bd,sum_eq_single i] at he'
  · have hi : p i * f i ∅ (origin ι) = mass (pureAxes ι n) ∅ (origin ι) * r := by
      simpa [cut,sgn,f] using he'
    refine ⟨eval (front 0) (f i ∅ (origin ι)),fun x => ?_⟩
    have hmass : eval (front x) (mass (pureAxes ι n) ∅ (origin ι)) = 1 := by
      simp [mass,origin,pureAxes,front,point]
    have h := congrArg (MvPolynomial.eval (front x)) hi
    rw [map_mul,map_mul,hmass,one_mul,(hf i).constant (hg i),mul_comm] at h
    exact h.symm
  · intro j _ hj
    have hv := (hf j).vanish (hg j) hj
    simp only [cut,notMem_empty,ite_false]
    change p j * (sgn ∅ j * f j ∅ (origin ι)) = 0
    rw [hv,mul_zero,mul_zero]
  · simp

theorem recover_complex {I : Type} [Fintype I] [Nonempty I] (hm : 4 ≤ Fintype.card ι)
    {p : ι → RingP ι} {x : I → Profile ι ℂ} (h : Maximal p x)
    {r : RingP ι} (hr : Form (D i) r) (hz : ∀ a, eval (front (x a)) r = 0) :
    ∃ c : ℂ, ∀ y, eval (front y) r = c * base p i y := by
  obtain ⟨n,_,ht⟩ := h.tower hr hz
  obtain ⟨a,ha,hc⟩ := cleared hm h.degree ht i
  exact at_vertex h.degree ha hr hc

end Recovery

end NashFacets
