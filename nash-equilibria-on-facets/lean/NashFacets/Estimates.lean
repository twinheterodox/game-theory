module

public import NashFacets.OpenGames
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

abbrev I := Fin 5
abbrev Point := I → ℝ
abbrev Mat := Matrix I I ℝ
abbrev Sys := System I ℝ
abbrev Mask := Face I

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}


theorem entry (x : Point) (i : I) : |x i| ≤ ‖x‖ := by
  simpa using norm_le_pi_norm x i

theorem change (i : I) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  exact entry (x-y) i

theorem center {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedBall z r ↔ ∀ i, |x i - z i| ≤ r := by
  simp only [mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hr,Pi.sub_apply,Real.norm_eq_abs]

theorem bound_update {v : ℝ} (hx : ‖x‖ ≤ 100) (i : I) (hv : |v| ≤ 100) :
    ‖update x i v‖ ≤ 100 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 100)).mpr fun j => ?_
  by_cases h : j = i
  · simpa [h] using hv
  · rw [update_of_ne h]
    exact (norm_le_pi_norm x j).trans hx

def Small (g : Point → ℝ) (K : ℝ) := ∀ a : I → Bool, |g (action ∘ a)| ≤ K

theorem wide (hg : Multi g) (hs : Small g (10^25)) (hx : ‖x‖ ≤ 100) :
    |g x| ≤ 10^37 := by
  have H (S : Finset I) (z : Point) (hz : ‖z‖ ≤ 100)
      (hb : ∀ i ∉ S, ∃ b, z i = action b) : |g z| ≤ 201^S.card * 10^25 := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      choose c hc using fun i => hb i (notMem_empty _)
      simpa [show z = action ∘ c from funext hc] using hs c
    | @insert i S hi ih =>
      have hv (b : Bool) : |g (update z i (action b))| ≤ 201^S.card * 10^25 := by
        refine ih _ (bound_update hz i (by cases b <;> norm_num [action])) fun j hj => ?_
        by_cases he : j = i
        · exact ⟨b,by rw [he,update_self]⟩
        · rw [update_of_ne he]
          exact hb _ (by simp [he,hj])
      have hi' := (entry z i).trans hz
      have hu : |1 - z i| ≤ 101 := by
        rw [abs_le] at *
        constructor <;> linarith
      rw [hg z i,card_insert_of_notMem hi,pow_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      refine (add_le_add (mul_le_mul hu (hv false) (abs_nonneg _) (by norm_num))
        (mul_le_mul hi' (hv true) (abs_nonneg _) (by norm_num))).trans ?_
      exact le_of_eq (by ring)
  refine (H univ x hx (by simp)).trans ?_
  norm_num [I]


theorem telescope {r L : ℝ} (hg : Multi g)
    (hs : ∀ w ∈ closedBall z r, ∀ i, |slope g w i| ≤ L)
    (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    |g x - g y| ≤ 5 * L * dist x y := by
  let p (S : Finset I) : Point := fun i => if i ∈ S then x i else y i
  have hr := (dist_nonneg (x:=x) (y:=z)).trans (mem_closedBall.mp hx)
  have hp (S) : p S ∈ closedBall z r := by
    refine (center hr).mpr fun i => ?_
    unfold p
    split
    · exact (center hr).mp hx i
    · exact (center hr).mp hy i
  have H (S : Finset I) : |g (p S) - g y| ≤ S.card * L * dist x y := by
    induction S using Finset.induction_on with
    | empty => simp [p]
    | @insert i S hi ih =>
      have he : p (insert i S) = update (p S) i (x i) := by
        funext j
        by_cases hj : j = i <;> simp [p,hj]
      rw [he,hg.update_eq,show p S i = y i by simp [p,hi],card_insert_of_notMem hi,
        Nat.cast_add,Nat.cast_one,add_sub_right_comm]
      refine (abs_add_le _ _).trans (le_trans (add_le_add ih (show _ ≤ dist x y * L from ?_)) (le_of_eq ?_))
      · rw [abs_mul]
        exact mul_le_mul (change i) (hs _ (hp S) i) (abs_nonneg _) dist_nonneg
      · ring
  simpa [p,I] using H univ

def rad : ℝ := 1 / 10^70

theorem rad_pos : 0 < rad := by unfold rad; positivity

theorem nearby (hg : Multi g) (hs : Small g (10^25)) (hz : ‖z‖ ≤ 50)
    (hx : x ∈ closedBall z rad) : |g x - g z| ≤ 1 / 10^30 := by
  have hw : closedBall z rad ⊆ closedBall (0:Point) 100 := by
    intro v hv
    rw [mem_closedBall,dist_zero_right]
    have h := dist_triangle v z 0
    rw [dist_zero_right,dist_zero_right] at h
    have hd := mem_closedBall.mp hv
    unfold rad at hd
    linarith
  have hL (v) (hv : v ∈ closedBall z rad) (i : I) : |slope g v i| ≤ 2 * 10^37 := by
    have hv' : ‖v‖ ≤ 100 := by simpa using hw hv
    rw [slope,two_mul]
    exact (abs_sub _ _).trans (add_le_add (wide hg hs (bound_update hv' i (by norm_num)))
      (wide hg hs (bound_update hv' i (by norm_num))))
  refine (telescope hg hL hx (mem_closedBall_self rad_pos.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (by positivity)).trans ?_
  norm_num [rad]

end Cert

end NashFacets
