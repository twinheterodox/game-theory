module

public import NashFacets.DegreeCases

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Cube
open MvPolynomial (coeff_mul)

abbrev part (d : ι → ℤ) : RingP ι →ₗ[ℂ] RingP ι := weightedHomogeneousComponent wt d

theorem part_self {d : ι → ℤ} {p : RingP ι} (hp : Form d p) : part d p = p := by
  apply MvPolynomial.ext
  intro m
  rw [part,coeff_weightedHomogeneousComponent]
  split
  · rfl
  · rename_i h
    exact (not_not.mp fun he => h (hp he)).symm

theorem part_mul {a b c : ι → ℤ} {p : RingP ι} (hp : Form a p)
    (he : c = a + b) (q : RingP ι) : part c (p*q) = p * part b q := by
  apply MvPolynomial.ext
  intro m
  rw [part,coeff_weightedHomogeneousComponent,coeff_mul,coeff_mul]
  by_cases hm : Finsupp.weight wt m = c
  · rw [ite_eq_left hm]
    refine sum_congr rfl fun w hw => ?_
    by_cases h : p.coeff w.1 = 0
    · simp [h]
    have ht := mem_antidiagonal.mp hw
    rw [← ht,map_add,hp h,he] at hm
    rw [part,coeff_weightedHomogeneousComponent,ite_eq_left (add_left_cancel hm)]
  · rw [ite_eq_right hm,eq_comm]
    apply sum_eq_zero
    intro w hw
    by_cases h : p.coeff w.1 = 0
    · simp [h]
    have hu : Finsupp.weight wt w.2 ≠ b := by
      intro heq
      apply hm
      rw [← mem_antidiagonal.mp hw,map_add,hp h,heq,he]
    rw [part,coeff_weightedHomogeneousComponent,ite_eq_right hu,mul_zero]

def select (n : ℕ) (d : ι → ℤ) (z : Panels ι) : Panels ι :=
  fun s v => part (degree n d s) (z s v)

omit [Fintype ι] in
theorem select_graded (n : ℕ) (d : ι → ℤ) (z : Panels ι) : Graded n d (select n d z) :=
  fun _ _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem delta_select (n : ℕ) (d : ι → ℤ) (z : Panels ι) :
    delta (pureAxes ι n) (select n d z) = select n d (delta (pureAxes ι n) z) := by
  ext s v : 2
  simp only [delta,select,map_sum,smul_eq_mul]
  refine sum_congr rfl fun j hj => ?_
  have he (p : RingP ι) : part (degree n d s) (sgn s j * p) = sgn s j * part (degree n d s) p :=
    signed _ _ _ (part _).toAddMonoidHom
  rw [he]
  congr 1
  simp only [edge,smul_eq_mul,map_sub,pureAxes,select]
  rw [part_mul ((isWeightedHomogeneous_X ℂ wt _).pow n) (degree_erase n d hj false),
      part_mul ((isWeightedHomogeneous_X ℂ wt _).pow n) (degree_erase n d hj true)]

omit [Fintype ι] in
theorem degree_row (n : ℕ) (i : ι) (s : Finset ι) {t : Finset ι} {j : ι} (h : j ∉ t) :
    degree n (twist i t) s = D j + degree n (twist i (insert j t)) s := by
  ext k
  simp only [degree,twist,sum_insert h,Pi.sub_apply,Pi.add_apply]
  ring

def panel (a : Family ι (RingP ι)) (t : Finset ι) : Panels ι := fun s v => a s v t

theorem delta_panel (d : Axes ι (RingP ι)) (a : Family ι (RingP ι)) (t : Finset ι) :
    delta d (panel a t) = panel (delta d a) t := by
  ext s v : 2
  simp only [panel,delta,Finset.sum_apply,edge,Pi.smul_apply,Pi.sub_apply]

theorem bd_part {p : ι → RingP ι} (hp : InDegrees p) (n : ℕ) (i : ι)
    (a : Family ι (RingP ι)) (s : Finset ι) (v : Mask ι) (t : Finset ι) :
    part (degree n (twist i t) s) (bd p (a s v) t) =
    bd p (fun u => select n (twist i u) (panel a u) s v) t := by
  simp only [bd,map_sum,cut]
  refine sum_congr rfl fun j _ => ?_
  split
  · simp
  · rename_i h
    rw [part_mul (hp j) (degree_row n i s h)]
    congr 1
    exact signed _ _ _ (part _).toAddMonoidHom

end Recovery

end NashFacets
