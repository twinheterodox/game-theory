module

public import NashFacets.Inverse

@[expose] public section
noncomputable section
namespace NashFacets
open Function

open Filter Set
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Face ι} {f : System ι ℝ} {x y : Profile ι ℝ} {u : Game ι}


omit [Fintype ι] [DecidableEq ι] in
theorem Nash.zero (h : Nash s f x) : vector (equations s f) x = 0 := by
  funext i
  have hh := h i
  cases he : s i with
  | none =>
    rw [he] at hh
    simpa [equations,he,vector] using hh.2.2
  | some b =>
    rw [he] at hh
    cases b <;> simp [equations,he,hh.1,action,vector]

theorem isolate (h : Regular s (rows u) x) {q : Game ι → Profile ι ℝ} (hx : q u = x)
    (hc : ContinuousAt q u) (hr : ∀ᶠ v in 𝓝 u, Regular s (rows v) (q v)) :
    ∀ᶠ z : Game ι × Profile ι ℝ in 𝓝 (u,x), Nash s (rows z.1) z.2 → q z.1 = z.2 := by
  let F := fun z : Game ι × Profile ι ℝ => vector (equations s (rows z.1)) z.2
  have hF : ContDiff ℝ 1 F := (smooth_equations s).2
  have hi : Injective (stateDerivative (𝕜 := ℝ) F (u,x)) := by
    have he : ⇑(stateDerivative (𝕜 := ℝ) F (u,x)) = (jac (equations s (rows u)) x).mulVec := by
      rw [stateDerivative_eq F (hF.differentiable (by norm_num) _)]
      exact funext (jac_apply ((smooth_equations s).1 u) x)
    rw [he]
    exact h.1.2
  obtain ⟨g,hg⟩ := branch_inverse hF hi
  have ht : Tendsto (fun v => (v,q v)) (𝓝 u) (𝓝 (u,x)) := by
    rw [← hx]
    exact continuousAt_id.prodMk hc
  have he : ∀ᶠ v in 𝓝 u, g v = q v := by
    filter_upwards [ht.eventually hg,hr] with v hv hv'
    exact hv hv'.nash.zero
  filter_upwards [hg,(continuous_fst.tendsto (u,x)).eventually he] with z hz hz' hn
  exact hz'.symm.trans (hz hn.zero)

end NashFacets
