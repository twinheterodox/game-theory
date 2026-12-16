module

public import NashFacets.Distinct

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


omit [Fintype ι] in
theorem both_ordinary (hi : i ∉ S) (hj : j ∉ S) (hs : 0 < S.card)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (h : Opposed S d e)
    (hx : AllBand ((S.erase u).erase v) x) (hix : band (x i)) (hjx : band (x j)) :
    ∃ y, Completion S i j u v d e x y := by
  let y := update (update x u (1/10)) v (9/10)
  have hu' : y u = 1/10 := by simp [y,hne]
  have hv' : y v = 9/10 := update_self ..
  have hstay (k : ι) (h₁ : k ≠ u) (h₂ : k ≠ v) : y k = x k := by simp [y,h₁,h₂]
  have hby (k : ι) (hk : k ∈ S) (h₁ : k ≠ u) (h₂ : k ≠ v) : band (y k) := by
    rw [hstay k h₁ h₂]
    exact hx k (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hk⟩⟩)
  have hir : band (y i) := by
    rw [hstay i (fun e => hi (e.symm ▸ hu)) (fun e => hi (e.symm ▸ hv))]
    exact hix
  have hjr : band (y j) := by
    rw [hstay j (fun e => hj (e.symm ▸ hu)) (fun e => hj (e.symm ▸ hv))]
    exact hjx
  have hp : P S y = 0 := prod_eq_zero hu (sub_eq_zero.mpr hu')
  have hr : R S y = 0 := prod_eq_zero hv (sub_eq_zero.mpr hv'.symm)
  have hpv : P (S.erase v) y = 0 := prod_eq_zero (mem_erase.mpr ⟨hne,hu⟩) (sub_eq_zero.mpr hu')
  have hru : R (S.erase u) y = 0 := prod_eq_zero (mem_erase.mpr ⟨hne.symm,hv⟩) (sub_eq_zero.mpr hv'.symm)
  have hpu : 0 < P (S.erase u) y := by
    apply prod_pos
    intro k hk
    obtain ⟨h₁,hk⟩ := mem_erase.mp hk
    by_cases h₂ : k = v
    · rw [h₂,hv']; norm_num
    · linarith [(hby k hk h₁ h₂).1]
  have hrv : 0 < R (S.erase v) y := by
    apply prod_pos
    intro k hk
    obtain ⟨h₂,hk⟩ := mem_erase.mp hk
    by_cases h₁ : k = u
    · rw [h₁,hu']; norm_num
    · linarith [(hby k hk h₁ h₂).2]
  refine ⟨y,hstay,by rw [hu']; exact low_free,by rw [hv']; exact high_free,
    fun _ _ => ⟨by rw [hu']; norm_num,hv'⟩,by simp [gate,hp,hr],by simp [gate,hp,hr],?_⟩
  rw [rankTwo,gate_slope hu hj,gate_slope hv hi,gate_slope hv hj,gate_slope hu hi,hpv,hru]
  simp only [mul_zero,zero_add,add_zero]
  intro he
  apply h.det hs hjr hir
  apply mul_right_cancel₀ (mul_pos hpu hrv).ne'
  linear_combination -he

end Switch

end NashFacets
