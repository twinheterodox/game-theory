module

public import NashFacets.CubeFaces

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Exception

abbrev V := Fin 4 → ℝ
abbrev I := Fin 3
abbrev X := Profile I ℝ

variable {i j k : I} {f : System I ℝ} {x y : X}

def form (j k : I) (c : V) (x : X) := payoff (c 0) (c 1) (c 2) (c 3) (x j) (x k)

def tests (j k : I) (x y : X) : V →ₗ[ℝ] ℝ × ℝ where
  toFun c := (form j k c x, form j k c y)
  map_add' c d := by ext <;> simp [form,payoff] <;> ring
  map_smul' a c := by ext <;> simp [form,payoff] <;> ring

theorem dimension (h : x j ≠ y j) (k : I) :
    Surjective (tests j k x y) ∧ Module.finrank ℝ (tests j k x y).ker = 2 := by
  have hs : Surjective (tests j k x y) := by
    rintro ⟨a,b⟩
    let d := (a-b)/(x j-y j)
    refine ⟨![a-d*x j,d,0,0],?_⟩
    have hd : d * (x j-y j) = a-b := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    ext <;> simp [tests,form,payoff]
    linarith
  have he := (tests j k x y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at he
  simp [V,Module.finrank_prod] at he
  exact ⟨hs,Nat.add_left_cancel (n:=2) (by exact he)⟩

theorem different (hf : Along opp f) (hx : Regular inside f x) (hy : Regular inside f y)
    (hne : x ≠ y) (i : I) : ∃ j, j ≠ i ∧ x j ≠ y j := by
  by_contra! h
  have he : update x i (y i) = y := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · rw [update_of_ne hj,h j hj]
  have hn : y i ≠ x i := fun e => hne (by simpa [e] using he)
  obtain ⟨σ,hσ⟩ := hx.pivot hf
  obtain ⟨j,hj⟩ := σ.surjective i
  have hs : slope (f j) x i ≠ 0 := by simpa only [eq_inside,hj] using hσ.slope_ne j
  have H := (hf j).1.update_eq x i (y i)
  rw [he,show f j y = 0 from hy.1.1 j,show f j x = 0 from hx.1.1 j,zero_add] at H
  exact mul_ne_zero (sub_ne_zero.mpr hn) hs H.symm


theorem form_fits (hi : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) (v : V) :
    Fits (opp i) (form j k v) := by
  constructor
  · intro z r
    by_cases hr : j = r
    · subst r; simp [form,payoff,hjk.symm]; ring
    by_cases hs : k = r
    · subst r; simp [form,payoff,hjk]; ring
    simp [form,hr,hs]
    ring
  · intro r hr z t
    have : r = i := by simpa [opp] using hr
    simp [this,form,hi,hk]

theorem unique_coeffs (hjk : j ≠ k) : Injective (form j k) := by
  intro c d he
  have h (a b : ℝ) := congrFun he (update (update 0 j a) k b)
  have h₀ := h 0 0
  have h₁ := h 1 0
  have h₂ := h 0 1
  have h₃ := h 1 1
  simp [form,hjk,payoff] at h₀ h₁ h₂ h₃
  funext l
  fin_cases l <;> simp <;> linarith


theorem alternative (hd : x j ≠ y j) (k : I) (c : V) :
    ∃ d ∈ (tests j k x y).ker, d ∉ Submodule.span ℝ {c} := by
  by_contra! hn
  have hh : (tests j k x y).ker ≤ Submodule.span ℝ {c} := fun _ h => hn _ h
  have hl : Module.finrank ℝ (Submodule.span ℝ {c}) ≤ 1 :=
    (finrank_span_le_card _).trans (by simp)
  have hb := (Submodule.finrank_mono hh).trans hl
  rw [(dimension hd k).2] at hb
  contradiction

open Filter
open scoped Topology

def vary (f : System I ℝ) (i j k : I) (v : V) := update f i (form j k v)

theorem stay {c : V} (h : Regular inside f x) (hc : form j k c = f i) :
    ∀ᶠ v in 𝓝 c, form j k v x = 0 → Regular inside (vary f i j k v) x := by
  have he : vary f i j k c = f := by rw [vary,hc,update_eq_self]
  have hd : Continuous (fun v => (jac (vary f i j k v) x).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro u r
    by_cases hu : u = i
    · simp [jac,slope,vary,hu,form,payoff]
      fun_prop
    · simp [jac,slope,vary,hu]
      exact continuous_const
  have hn : (jac (vary f i j k c) x).det ≠ 0 := by rw [he]; exact jac_det.mp h.1.2
  filter_upwards [hd.continuousAt.tendsto.eventually_ne hn] with v hv hz
  refine ⟨⟨?_,jac_det.mpr hv⟩,fun r => h.2 r⟩
  intro r
  by_cases hr : r = i
  · simpa [hr,vary] using hz
  · simpa [vary,hr] using (show f r x = 0 from h.1.1 r)

end Exception

end NashFacets
