module

public import NashFacets.Scaled

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}

open SplitFive


structure Box where
  u : DataPoint
  b : DataMat

def testBox (s : Mask) (a : Box) : Bool :=
  decide (∀ i, |a.u i| ≤ 50 * D ∧ |raw s a.u i| * 10^100 ≤ scale ∧
    ∀ j, |a.b i j| ≤ 10^10 * E ∧ |residual s a.u a.b i j| * 100 ≤ E * scale)

theorem raw_test {a : Box} (h : testBox s a = true) :
    Test (equations s specified) (lift D a.u) (matrix a.b) := by
  unfold testBox at h
  have ht := of_decide_eq_true h
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs,lift,abs_div,abs_of_pos dpos,div_le_iff₀ dpos]
    exact_mod_cast (ht i).1
  · intro i
    have he : |(raw s a.u i : ℝ)| * 10^100 ≤ (scale : ℝ) := by exact_mod_cast (ht i).2.1
    rw [raw_eq,abs_mul,abs_of_pos spos,mul_assoc] at he
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left (by simpa using he : (scale:ℝ) * _ ≤ (scale:ℝ) * 1) spos
  · intro i j
    rw [matrix,Matrix.of_apply,abs_div,abs_of_pos epos,div_le_iff₀ epos]
    exact_mod_cast ((ht i).2.2 j).1
  · intro i j
    have hp := mul_pos epos spos
    have he : |(residual s a.u a.b i j : ℝ)| * 100 ≤ (E:ℝ) * scale := by
      exact_mod_cast ((ht i).2.2 j).2
    rw [residual_eq,abs_mul,abs_of_pos hp,mul_comm _ ((E:ℝ)*scale),mul_assoc] at he
    rw [le_div_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_left _ hp
    rwa [mul_one]

theorem witness {a : Box} (h : testBox s a = true) :
    ∃ x ∈ closedBall (lift D a.u) rad, Simple (equations s specified) x :=
  (raw_test h).exists_root (fun i => (equations_fit _ fit i).1) (eq_small s)

end Cert

end NashFacets
