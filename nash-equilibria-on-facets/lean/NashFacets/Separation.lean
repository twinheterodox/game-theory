module

public import NashFacets.Switch

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


def AllBand (S : Finset ι) (x : Profile ι ℝ) := ∀ j ∈ S, band (x j)
def UnitScale (S : Finset ι) (d : ℝ) := d = low S ∨ d = high S
def Opposed (S : Finset ι) (d e : ℝ) :=
  (d = low S ∧ e = high S) ∨ (e = low S ∧ d = high S)

section
omit [Fintype ι] [DecidableEq ι]

theorem Opposed.symm (h : Opposed S d e) : Opposed S e d := or_comm.mp h
theorem Opposed.left (h : Opposed S d e) : UnitScale S d := h.imp And.left And.right

theorem UnitScale.pos (h : UnitScale S d) : 0 < d := by
  rcases h with rfl|rfl <;> simp only [low,high] <;> positivity

theorem AllBand.p (h : AllBand S x) : 0 < P S x :=
  prod_pos fun j hj => by linarith [(h j hj).1]

theorem AllBand.r (h : AllBand S x) : 0 < R S x :=
  prod_pos fun j hj => by linarith [(h j hj).2]

theorem AllBand.p_le (h : AllBand S x) : P S x ≤ R S x :=
  prod_le_prod₀ (fun j hj => by linarith [(h j hj).1]) (fun j hj => by linarith [(h j hj).2])

theorem AllBand.r_le (h : AllBand S x) : R S x ≤ 7^S.card * P S x := by
  suffices R S x ≤ ∏ k ∈ S, 7*(x k - 1/10) by simpa [P,prod_mul_distrib] using this
  exact prod_le_prod₀ (fun j hj => by linarith [(h j hj).2]) (fun j hj => by linarith [(h j hj).1])

theorem Scale_low (S : Finset ι) {t : ℝ} (h : band t) :
    low S * t * 7^S.card < 1-t := by
  have hp : 0 < (7:ℝ)^S.card + 1 := by positivity
  unfold low
  field_simp
  nlinarith [h.2,mul_pos (show 0 < 1 - 2*t by linarith [h.2])
      (show 0 < (7:ℝ)^S.card by positivity)]

theorem Scale_high (hs : 0 < S.card) {t : ℝ} (h : band t) :
    1-t < high S * t := by
  have hp : (7:ℝ)^1 ≤ (7:ℝ)^S.card := pow_le_pow_right₀ (by norm_num) hs
  have hq : 8 ≤ high S := by unfold high; norm_num at hp; linarith
  nlinarith [h.1]

theorem UnitScale.separate (h : UnitScale S d) (hs : 0 < S.card) (hx : AllBand S x)
    (hj : band (x j)) : gate S j d x ≠ 0 := by
  rcases h with rfl|rfl
  · have hlt := mul_lt_mul_of_pos_right (Scale_low S hj) hx.p
    have hle := mul_le_mul_of_nonneg_left hx.r_le
      (mul_pos (UnitScale.pos (d := low S) (Or.inl rfl)) hj.valid.1).le
    exact (sub_pos.mpr (hle.trans_lt (by rwa [← mul_assoc]))).ne'
  · have hlt := mul_lt_mul_of_pos_right (Scale_high hs hj) hx.r
    have hle := mul_le_mul_of_nonneg_left hx.p_le (sub_pos.mpr hj.valid.2).le
    exact (sub_neg.mpr (hle.trans_lt hlt)).ne

theorem low_lt_high (hs : 0 < S.card) {u v : ℝ} (hu : band u) (hv : band v) :
    low S*u*(1-v) < high S*v*(1-u) := by
  have hle := one_le_pow₀ (show 1 ≤ (7:ℝ) by norm_num) (n := S.card)
  have hp : 0 < low S * u := mul_pos (UnitScale.pos (Or.inl rfl)) hu.valid.1
  have hlt := (le_mul_of_one_le_right hp.le hle).trans_lt (Scale_low S hu)
  exact (mul_lt_mul_of_pos_right hlt (sub_pos.mpr hv.valid.2)).trans
    (by rw [mul_comm (1-u)]; exact mul_lt_mul_of_pos_right (Scale_high hs hv) (sub_pos.mpr hu.valid.2))

theorem Opposed.det (h : Opposed S d e) (hs : 0 < S.card) {u v : ℝ}
    (hu : band u) (hv : band v) : d*u*(1-v) ≠ e*v*(1-u) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (low_lt_high hs hu hv).ne
  · exact (low_lt_high hs hv hu).ne'

theorem Opposed.avoid (h : Opposed S d e) (hs : 0 < S.card) (hi : band (x i))
    (hr : 0 < R S x) (ha : gate S i d x = 0) (hb : gate S j e x = 0) : ¬ band (x j) := by
  intro hj
  apply h.det hs hi hj
  apply mul_right_cancel₀ hr.ne'
  unfold gate at ha hb
  linear_combination (1-x i)*hb - (1-x j)*ha
end

end Switch

end NashFacets
