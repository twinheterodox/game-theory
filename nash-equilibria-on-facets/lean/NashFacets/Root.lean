module

public import NashFacets.Newton

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}


open scoped NNReal

structure Test (f : Sys) (z : Point) (B : Mat) : Prop where
  init : ‖z‖ ≤ 50
  approx : ∀ i, |f i z| ≤ 1/10^100
  size : ∀ i j, |B i j| ≤ 10^10
  near : ∀ i j, |(1 - B * jac f z) i j| ≤ 1/100

theorem Test.first (h : Test f z B) : dist (vector (step B f) z) z ≤ rad / 2 := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by have := rad_pos; positivity)]
  intro i
  simp only [vector,step,Pi.sub_apply,Real.norm_eq_abs,sub_right_comm (z i),sub_self,zero_sub,abs_neg]
  refine (sum_five _ (M:=10^10 * (1/10^100)) ?_).trans (by norm_num [rad])
  intro j
  rw [abs_mul]
  exact mul_le_mul (h.size i j) (h.approx j) (abs_nonneg _) (by norm_num)

theorem Test.exists_root (h : Test f z B) (hf : ∀ i, Multi (f i))
    (hs : ∀ i, Small (f i) (10^10)) :
    ∃ x ∈ closedBall z rad, Simple f x := by
  let H := vector (step B f)
  let S := closedBall z rad
  have herr (w) (hw : w ∈ S) (i j : I) : |slope (step B f i) w j| ≤ 1/10 := by
    refine step_error (step_multi B hf i) (step_small hs h.size i) h.init ?_ hw j
    intro r
    have hn := h.near i r
    rw [← step_jac] at hn
    exact hn
  have hL : LipschitzOnWith (1/2 : ℝ≥0) H S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [dist_eq_norm (H u),pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    refine (telescope (step_multi B hf i) (fun w hw => herr w hw i) hu hv).trans ?_
    push_cast
    exact le_of_eq (by ring)
  have hm : Set.MapsTo H S S := by
    intro u hu
    have hd := hL.dist_le_mul u hu z (show z ∈ S from mem_closedBall_self rad_pos.le)
    have he : dist (H z) z ≤ rad/2 := h.first
    have ht := mem_closedBall.mp hu
    apply mem_closedBall.mpr
    push_cast at hd
    linarith [dist_triangle (H u) (H z) z]
  have hc : ContractingWith (1/2 : ℝ≥0) (hm.restrict H S S) :=
    ⟨by norm_num,lipschitzOnWith_iff_restrict.mp hL⟩
  let : Nonempty S := ⟨⟨z,mem_closedBall_self rad_pos.le⟩⟩
  let w : S := hc.fixedPoint
  have hw : H w = w := congrArg Subtype.val hc.fixedPoint_isFixedPt
  have hn : ∀ i j, |(1 - B * jac f w) i j| ≤ 1/10 := by
    rw [← step_jac]
    exact herr w w.property
  obtain ⟨hb,hj⟩ := unit_pair hn
  refine ⟨w,w.property,?_,hj⟩
  have hz : vector f w = 0 := by
    apply hb
    rw [Matrix.mulVec_zero]
    exact sub_eq_self.mp (show w.val - B.mulVec (vector f w) = w.val from hw)
  exact fun i => congrFun hz i

end Cert

end NashFacets
