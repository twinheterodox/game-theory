module

public import NashFacets.PairBound

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


def thresholds (b : ι → ℝ) : System ι ℝ := fun i => factors (opp i) (fun _ => b i)

def thresholdFactors {κ : Type} [DecidableEq κ] (c : ι → κ) (b : ι → ℝ) : Factors c :=
  ⟨fun i k => factors ((fiber c k).erase i) (fun _ => b i),fun _ _ => factors_fits _ _⟩

theorem threshold_formula {κ : Type} [Fintype κ] [DecidableEq κ] (c : ι → κ) (b : ι → ℝ) :
    (thresholdFactors c b).game = thresholds b := by
  funext i x
  have he (k : κ) : (fiber c k).erase i = (opp i).filter (fun j => c j = k) := by
    ext j
    simp [opp]
  simp only [Factors.game,thresholdFactors,factors,he,thresholds]
  exact prod_fiberwise (opp i) c (fun j => x j - b i)

theorem thresholds_fit (b : ι → ℝ) : Along opp (thresholds b) := fun _ => factors_fits _ _

omit [Fintype ι] in
theorem factor_slope {S : Finset ι} {x : Profile ι ℝ} {b : ι → ℝ} {i : ι} (hi : i ∈ S) :
    slope (factors S b) x i = factors (S.erase i) b x := by
  rw [slope,factors_used _ _ hi,factors_used _ _ hi]
  ring

theorem factors_diff {S : Finset ι} {x : Profile ι ℝ} {b : ι → ℝ} {i : ι}
    (hi : i ∈ S) (hx : x i = b i) (v : Profile ι ℝ) :
    diffRow (factors S b) x v = factors (S.erase i) b x * v i := by
  unfold diffRow
  rw [sum_eq_single i]
  · rw [factor_slope hi]
  · intro j _ hj
    by_cases he : j ∈ S
    · rw [factor_slope he, factors, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,hi⟩)
        (sub_eq_zero.mpr hx),zero_mul]
    · rw [(factors_fits S b).slope_zero he,zero_mul]
  · simp

def chosen (b : ι → ℝ) (s : Face ι) (i : ι) := (s i).elim (b i) action

def pin (p : ι → ℝ) (σ : Equiv.Perm ι) : Profile ι ℝ := p ∘ σ.symm

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem pin_move (p : ι → ℝ) (σ : Equiv.Perm ι) (i : ι) : pin p σ (σ i) = p i :=
  congrArg p (σ.symm_apply_apply i)

omit [Fintype ι] [DecidableEq ι] in
theorem pin_inj {p : ι → ℝ} (hp : Injective p) : Injective (pin p) := by
  intro σ τ he
  apply Equiv.ext
  intro i
  have h : σ.symm (τ i) = i := hp ((congrFun he (τ i)).trans (pin_move p τ i))
  exact ((σ.symm_apply_eq).mp h).symm

variable {b : ι → ℝ} {s : Face ι} {σ : Equiv.Perm ι}

theorem pin_simple (hσ : ∀ i, σ i ∈ allowed s i) (hi : Injective (chosen b s)) :
    Simple (equations s (thresholds b)) (pin (chosen b s) σ) := by
  let x := pin (chosen b s) σ
  have he (i : ι) : x (σ i) = chosen b s i := pin_move _ _ _
  have hm := (allowed_iff σ).mp hσ
  apply simple_iff.mpr
  constructor
  · intro i
    cases hs : s i with
    | none =>
      have hne : σ i ≠ i := (hm i).mpr ((mixer_mem _).mpr hs)
      simp only [equations,hs,thresholds,factors]
      exact prod_eq_zero (mem_erase.mpr ⟨hne,mem_univ _⟩)
        (sub_eq_zero.mpr (by simp [chosen,hs]))
    | some a =>
      have hfix : σ i = i := by simpa [allowed,hs] using hσ i
      simpa [equations,hs,sub_eq_zero,x,chosen,hfix] using he i
  · intro v hv
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    have hh := hv i
    cases hs : s i with
    | none =>
      have hne : σ i ≠ i := (hm i).mpr ((mixer_mem _).mpr hs)
      have ht : σ i ∈ opp i := mem_erase.mpr ⟨hne,mem_univ _⟩
      have hxi : x (σ i) = b i := by simpa [chosen,hs] using he i
      have hprod : factors ((opp i).erase (σ i)) (fun _ => b i) x ≠ 0 := by
        apply prod_ne_zero_iff.mpr
        intro l hl
        apply sub_ne_zero.mpr
        rw [← hxi]
        exact (hi.comp σ.symm.injective).ne (mem_erase.mp hl).1
      change diffRow (equations s (thresholds b) i) x v = 0 at hh
      unfold equations thresholds at hh
      simp only [hs] at hh
      rw [factors_diff ht hxi] at hh
      exact (mul_eq_zero.mp hh).resolve_left hprod
    | some a =>
      have hfix : σ i = i := by simpa [allowed,hs] using hσ i
      unfold equations at hh
      simp only [hs,diffRow_pin] at hh
      rw [hfix]; exact hh

end NashFacets
