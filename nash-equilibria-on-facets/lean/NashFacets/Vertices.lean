module

public import NashFacets.Integral

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}

open SplitFive


def encode (a : I → Bool) : DataPoint := fun i => if a i then 1 else 0

theorem encode_eq (a : I → Bool) : lift 1 (encode a) = action ∘ a := by
  funext i
  cases h : a i <;> simp [lift,encode,action,h]

theorem vertex_eq (a : I → Bool) (i : I) :
    (intF 1 (encode a) i : ℝ) = (denom 1 : ℝ) * specified i (action ∘ a) := by
  rw [intF_eq (by decide),encode_eq]

theorem rational : RationalGame (tabulate specified) := by
  apply AtVertices.rational
  intro i a
  refine ⟨(intF 1 (encode a) i : ℚ) / (denom 1 : ℚ),?_⟩
  push_cast
  rw [div_eq_iff (denom_pos (by decide : (0:ℤ)<1)).ne',vertex_eq,mul_comm]

set_option maxHeartbeats 500000 in
theorem small_data : ∀ i : I, ∀ a : I → Bool, |intF 1 (encode a) i| ≤ 10^10 * denom 1 := by
  decide +kernel

theorem small (i : I) : Small (specified i) (10^10) := by
  intro a
  have hh : |(intF 1 (encode a) i : ℝ)| ≤ 10^10 * (denom 1 : ℝ) := by
    exact_mod_cast small_data i a
  have hd := denom_pos (by decide : (0:ℤ)<1)
  rw [vertex_eq,abs_mul,abs_of_pos hd,mul_comm] at hh
  exact le_of_mul_le_mul_right hh hd

theorem eq_small (s : Mask) (i : I) : Small (equations s specified i) (10^10) := by
  intro a
  cases h : s i with
  | none => simpa [equations,h] using small i a
  | some b =>
    cases b <;> cases e : a i <;> norm_num [equations,h,action,e]

end Cert

end NashFacets
