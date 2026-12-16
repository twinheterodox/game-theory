module

public import NashFacets.Saturate
public import NashFacets.Three

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function


theorem affine.through {f : ℝ → ℝ} (h : affine f) {t : ℝ} (ht : f t = 0) (x : ℝ) :
    f x = (f 1 - f 0) * (x - t) := by
  have hx := h x
  have he := h t
  unfold mix at hx he
  linear_combination hx - he + ht

theorem affine.opposite {f : ℝ → ℝ} (h : affine f) {t : ℝ} (ht : f t = 0)
    (hi : t ∈ Set.Ioo (0:ℝ) 1) (hn : f 1 - f 0 ≠ 0) : f 0 * f 1 < 0 := by
  let m := f 1 - f 0
  have he : f 0 * f 1 = m^2 * ((0-t)*(1-t)) := by
    calc
      _ = (m * (0-t)) * (m * (1-t)) := congrArg₂ (· * ·) (h.through ht 0) (h.through ht 1)
      _ = _ := by ring
  rw [he]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hi.1) (sub_pos.mpr hi.2))

/-- The repeated vertical label and one horizontal label exclude their interior completion. -/
theorem crossing {H : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {u v e w r t : ℝ}
    (ha : ∀ y, affine fun x => H x y) (hb : ∀ x, affine (H x)) (hl : affine L)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (h0 : H 0 u = 0) (h1 : H 1 v = 0) (hs : L u * L v < 0)
    (he : e = 0 ∨ e = 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : H w e = 0) (hn : H 1 e - H 0 e ≠ 0)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (ht : L t = 0) (hz : H r t = 0) : False := by
  have hp : 0 < (e-u)*(e-v) := by
    rcases he with rfl|rfl
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hu.1) (sub_neg.mpr hv.1)
    · exact mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)
  have hneg : (t-u)*(t-v) < 0 := by
    apply neg_of_mul_neg_left _ (sq_nonneg (L 1 - L 0))
    rw [hl.through ht u,hl.through ht v] at hs
    convert hs using 1
    ring
  have hd : (H 0 1 - H 0 0) * (H 1 1 - H 1 0) < 0 := by
    have hprod : H 0 e * H 1 e < 0 := (ha e).opposite hh hw hn
    rw [(hb 0).through h0 e,(hb 1).through h1 e] at hprod
    apply neg_of_mul_neg_left _ hp.le
    convert hprod using 1
    ring
  have hpos : 0 < H 0 t * H 1 t := by
    rw [(hb 0).through h0 t,(hb 1).through h1 t]
    convert mul_pos_of_neg_of_neg hd hneg using 1
    ring
  by_cases heq : H 1 t - H 0 t = 0
  · have ha' := (ha t).through hz 0
    simp only [heq,zero_mul] at ha'
    rw [ha',zero_mul] at hpos
    exact lt_irrefl _ hpos
  exact (not_lt.mpr hpos.le) ((ha t).opposite hz hr heq)

variable {ι : Type} [Fintype ι] [DecidableEq ι]


omit [Fintype ι] in
theorem Multi.section_affine {g : Profile ι ℝ → ℝ} (h : Multi g)
    (x : Profile ι ℝ) (i : ι) : affine fun u => g (update x i u) := by
  intro u
  simpa only [update_self,update_idem,mix] using h (update x i u) i

end NashFacets
