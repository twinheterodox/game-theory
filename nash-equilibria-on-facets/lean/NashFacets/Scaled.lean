module

public import NashFacets.Vertices

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}

open SplitFive


def D : ℤ := 10^140
def E : ℤ := 10^40
def scale : ℤ := denom D

theorem dpos : 0 < (D:ℝ) := by unfold D; positivity
theorem epos : 0 < (E:ℝ) := by unfold E; positivity
theorem spos : 0 < (scale:ℝ) := denom_pos (by decide)

def raw (s : Mask) (u : DataPoint) (i : I) : ℤ :=
  match s i with
  | none => intF D u i
  | some b => 434160000000 * D^4 * (u i - if b then D else 0)

theorem raw_eq (u : DataPoint) (i : I) :
    (raw s u i : ℝ) = (scale : ℝ) * equations s specified i (lift D u) := by
  unfold raw equations
  cases h : s i with
  | none => exact intF_eq (by decide) u i
  | some b =>
    have := dpos
    cases b <;> simp only [scale,denom,action,lift,ite_true,Bool.false_eq_true,ite_false] <;>
      push_cast <;> field_simp
    ring

def deriv (s : Mask) (u : DataPoint) (i j : I) :=
  raw s (update u j D) i - raw s (update u j 0) i

theorem deriv_eq (u : DataPoint) (i j : I) :
    (deriv s u i j : ℝ) = (scale : ℝ) * jac (equations s specified) (lift D u) i j := by
  have he : lift D (update u j D) = update (lift D u) j 1 := by
    funext r
    by_cases h : r = j <;> simp [h,lift,dpos.ne']
  have hz : lift D (update u j 0) = update (lift D u) j 0 := by
    funext r
    by_cases h : r = j <;> simp [h,lift]
  rw [deriv,Int.cast_sub,raw_eq,raw_eq,he,hz,← mul_sub]
  rfl

abbrev DataMat := I → I → ℤ

def matrix (b : DataMat) : Mat := Matrix.of fun i j => (b i j : ℝ) / E

def residual (s : Mask) (u : DataPoint) (b : DataMat) (i j : I) :=
  let a := fun k => b i k * deriv s u k j
  (if i = j then E*scale else 0) - (a 0 + a 1 + a 2 + a 3 + a 4)

theorem residual_eq (u : DataPoint) (b : DataMat) (i j : I) :
    (residual s u b i j : ℝ) =
      ((1 - matrix b * jac (equations s specified) (lift D u)) i j) * (E * (scale:ℝ)) := by
  have := epos
  simp only [residual,Int.cast_sub,Int.cast_add,Int.cast_mul,deriv_eq,apply_ite Int.cast,
    Int.cast_zero,Matrix.sub_apply,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_five,
    matrix,Matrix.of_apply]
  split <;> field_simp
  ring

end Cert

end NashFacets
