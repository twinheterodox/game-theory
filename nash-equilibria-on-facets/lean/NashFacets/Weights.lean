module

public import NashFacets.Boundary

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Cube

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]


variable {V : Type} [AddCommGroup V] [Module R V]

def mass (d : Axes ι R) (s : Finset ι) (v : Mask ι) : R :=
  ∏ j, if j ∈ s then d j false * d j true else d j (v j)

def scale (d : Axes ι R) (a : Table ι V) : Table ι V :=
  fun s v => mass d s v • a s v

def aug (d : Axes ι R) (r : V) : Table ι V :=
  fun s v => if s = ∅ then mass d s v • r else 0

variable (d e : Axes ι R) (s : Finset ι) (v : Mask ι)

theorem mass_mul : mass (d*e) s v = mass d s v * mass e s v := by
  unfold mass
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [Pi.mul_apply]
  split <;> ring

theorem mass_erase {i : ι} (hi : i ∈ s) (b : Bool) :
    d i (!b) * mass d (s.erase i) (update v i b) = mass d s v := by
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
    (fun j => if j ∈ s then d j false * d j true else d j (v j)) (mem_univ i),
    ← mul_assoc]
  congr 1
  · cases b <;> simp [hi,mul_comm]
  · exact prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]

theorem scale_delta (a : Table ι V) :
    delta (d*e) (scale e a) s v = mass e s v • delta d a s v := by
  unfold delta
  rw [smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [smul_comm (mass e s v) (sgn s i : R)]
  congr 1
  simp only [edge,Pi.mul_apply,scale,smul_sub,smul_smul,mul_assoc]
  have h := mass_erase e s v hi true
  have k := mass_erase e s v hi false
  rw [Bool.not_true] at h
  rw [Bool.not_false] at k
  rw [h,k,mul_comm (d i false),mul_comm (d i true)]

theorem scale_aug (r : V) :
    aug (d*e) r s v = mass e s v • aug d r s v := by
  unfold aug
  split
  · rw [mass_mul,mul_comm,smul_smul]
  · rw [smul_zero]

theorem edge_aug (r : V) {i : ι} (hi : i ∈ s) : edge d i (aug d r (s.erase i)) v = 0 := by
  unfold edge aug
  split
  · have h := mass_erase d s v hi true
    have k := mass_erase d s v hi false
    rw [Bool.not_true] at h
    rw [Bool.not_false] at k
    rw [smul_smul,smul_smul,h,k,sub_self]
  · simp

theorem aug_delta (r : V) : delta d (aug d r) = 0 := by
  ext t w
  exact sum_eq_zero fun i hi => by rw [edge_aug d t w r hi,smul_zero]

theorem scale_one (a : Table ι V) : scale (1 : Axes ι R) a = a := by
  ext t w
  simp [scale,mass]

end Cube

end NashFacets
