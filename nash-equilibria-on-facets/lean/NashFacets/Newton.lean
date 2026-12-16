module

public import NashFacets.Estimates

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}


def step (B : Mat) (f : Sys) : Sys :=
  fun i z => z i - ∑ j, B i j * f j z

theorem step_multi (B : Mat) (hf : ∀ i, Multi (f i)) (i : I) : Multi (step B f i) := by
  intro z k
  have h : (∑ j, B i j * f j z) =
      (1-z k) * (∑ j, B i j * f j (update z k 0)) + z k * (∑ j, B i j * f j (update z k 1)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hf j z k]
    ring
  unfold step
  rw [h]
  by_cases he : i = k <;> simp [he] <;> ring

theorem step_jac (B : Mat) (f : Sys) (z : Point) :
    jac (step B f) z = 1 - B * jac f z := by
  ext i k
  simp only [jac,Matrix.of_apply,slope,step,Matrix.sub_apply,Matrix.one_apply,
    Matrix.mul_apply,mul_sub,sum_sub_distrib]
  by_cases h : i = k <;> simp [h]
  ring

theorem sum_five (a : I → ℝ) {M : ℝ} (h : ∀ i, |a i| ≤ M) :
    |∑ i, a i| ≤ 5 * M := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  simp [I]

theorem step_small (hf : ∀ i, Small (f i) (10^10))
    (hb : ∀ i j, |B i j| ≤ 10^10) (i : I) : Small (step B f i) (10^25) := by
  intro a
  have h : |(action ∘ a) i| ≤ 1 := by cases h : a i <;> norm_num [h,action]
  refine (abs_sub _ _).trans ((add_le_add h (sum_five _ (M := 10^10 * 10^10) ?_)).trans
    (by norm_num))
  intro j
  rw [abs_mul]
  exact mul_le_mul (hb i j) (hf j a) (abs_nonneg _) (by norm_num)

theorem step_error (hg : Multi g) (hs : Small g (10^25)) (hz : ‖z‖ ≤ 50)
    (he : ∀ i, |slope g z i| ≤ 1/100) (hx : x ∈ closedBall z rad) (i : I) :
    |slope g x i| ≤ 1/10 := by
  have h (b : Bool) :
      |g (update x i (action b)) - g (update z i (action b))| ≤ 1/10^30 := by
    refine nearby (g:=fun w => g (update w i (action b))) (hg.fix i _) ?_ hz hx
    intro a
    have hh : update (action ∘ a) i (action b) = action ∘ update a i b := by
      funext r
      by_cases hr : r = i <;> simp [hr]
    simpa only [hh] using hs (update a i b)
  have hu := h true
  have hv := h false
  have hw := he i
  simp only [action,ite_true,Bool.false_eq_true,ite_false,slope,abs_le] at hu hv hw ⊢
  constructor <;> linarith


theorem unit_pair {J : Mat} (h : ∀ i j, |(1 - B * J) i j| ≤ 1/10) :
    Injective B.mulVec ∧ Injective J.mulVec := by
  have hz (w : Point) (hw : (B * J).mulVec w = 0) : w = 0 := by
    have he : (1 - B * J).mulVec w = w := by rw [Matrix.sub_mulVec,hw,Matrix.one_mulVec,sub_zero]
    have hle : ‖w‖ ≤ 5 * (1/10 * ‖w‖) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 5 * (1/10 * ‖w‖))).mpr ?_
      intro i
      rw [Real.norm_eq_abs,← congrFun he i]
      refine sum_five (fun j => (1 - B * J) i j * w j) fun j => ?_
      rw [abs_mul]
      exact mul_le_mul (h i j) (entry w j) (abs_nonneg _) (by norm_num)
    exact norm_eq_zero.mp (by linarith [norm_nonneg w])
  have hi : Injective (B * J).mulVec := fun u v huv => sub_eq_zero.mp
    (hz _ (by rw [Matrix.mulVec_sub,huv,sub_self]))
  rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,
    isUnit_iff_ne_zero,mul_ne_zero_iff] at hi
  simpa only [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero] using hi

end Cert

end NashFacets
