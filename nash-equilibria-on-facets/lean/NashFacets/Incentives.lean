module

public import NashFacets.Validation

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}

open SplitFive


def T : ℤ := 10^12

def positive (u : DataPoint) (i : I) (b : Bool) : Prop :=
  if b then scale < T * intF D u i else T * intF D u i < -scale

instance (u : DataPoint) (i : I) (b : Bool) : Decidable (positive u i b) := by
  unfold positive
  infer_instance

def yes (s : Mask) (u : DataPoint) (i : I) : Bool :=
  match s i with
  | none => decide (D < T*u i ∧ T*u i < (T-1)*D)
  | some b => decide (positive u i b)

def no (s : Mask) (u : DataPoint) (i : I) : Bool :=
  match s i with
  | none => decide (T*u i < -D ∨ (T+1)*D < T*u i)
  | some b => decide (positive u i (!b))

variable {u : DataPoint} {i : I}

theorem pure_sign (hz : ‖lift D u‖ ≤ 50)
    (hx : x ∈ closedBall (lift D u) rad) {b} (hp : positive u i b) :
    test (some b) (x i) (specified i x) := by
  have hs : Small (specified i) (10^25) := fun a => (small i a).trans (by norm_num)
  have hb := abs_le.mp (nearby (fit i).1 hs hz hx)
  have he : (intF D u i : ℝ) = (scale:ℝ) * specified i (lift D u) := intF_eq (by decide) _ _
  cases b
  · have h : (10:ℝ)^12 * (intF D u i : ℝ) < -(scale:ℝ) := by
      exact_mod_cast (show 10^12 * intF D u i < -scale from hp)
    rw [he,mul_left_comm] at h
    have hh := lt_of_mul_lt_mul_left (show (scale:ℝ) * _ < (scale:ℝ) * (-1) by
      simpa using h) spos.le
    change specified i x < 0
    linarith
  · have h : (scale:ℝ) < (10:ℝ)^12 * (intF D u i : ℝ) := by
      exact_mod_cast (show scale < 10^12 * intF D u i from hp)
    rw [he,mul_left_comm] at h
    have hh := lt_of_mul_lt_mul_left (show (scale:ℝ) * 1 < (scale:ℝ) * _ by
      simpa using h) spos.le
    change 0 < specified i x
    linarith

theorem margin (hx : x ∈ closedBall (lift D u) rad) (i : I) :
    -(D:ℝ) ≤ 10^12 * (x i * D - (u i:ℝ)) ∧ 10^12 * (x i * D - (u i:ℝ)) ≤ (D:ℝ) := by
  have h := (center rad_pos.le).mp hx i
  rw [lift,sub_div' dpos.ne',abs_div,abs_of_pos dpos,div_le_iff₀ dpos,rad,abs_le] at h
  constructor <;> linarith [dpos]


theorem yes_sound (hz : ‖lift D u‖ ≤ 50)
    (hx : x ∈ closedBall (lift D u) rad) (hy : yes s u i = true) :
    test (s i) (x i) (specified i x) := by
  unfold yes at hy
  cases h : s i with
  | some b =>
    rw [h] at hy
    exact pure_sign hz hx (of_decide_eq_true hy)
  | none =>
    rw [h] at hy
    have H : (D:ℝ) < 10^12*(u i:ℝ) ∧ 10^12*(u i:ℝ) < (10^12-1)*(D:ℝ) := by
      unfold T at hy
      exact_mod_cast of_decide_eq_true hy
    have hm := margin hx i
    change 0 < x i ∧ x i < 1
    constructor <;> apply lt_of_mul_lt_mul_right _ dpos.le <;> linarith

theorem no_sound (hz : ‖lift D u‖ ≤ 50)
    (hx : x ∈ closedBall (lift D u) rad) (hn : no s u i = true) :
    ¬ Nash s specified x := by
  intro he
  have hh := he i
  unfold no at hn
  cases h : s i with
  | some b =>
    rw [h] at hn hh
    have hu := pure_sign (b:=!b) hz hx (of_decide_eq_true hn)
    cases b
    · exact (not_lt_of_ge hh.2) hu
    · exact (not_lt_of_ge hh.2) hu
  | none =>
    rw [h] at hn hh
    have H : 10^12*(u i:ℝ) < -(D:ℝ) ∨ (10^12+1)*(D:ℝ) < 10^12*(u i:ℝ) := by
      unfold T at hn
      exact_mod_cast of_decide_eq_true hn
    have hm := margin hx i
    rcases H with h₁ | h₂
    · linarith [mul_pos hh.1 dpos]
    · linarith [mul_lt_mul_of_pos_right hh.2.1 dpos]

end Cert

end NashFacets
