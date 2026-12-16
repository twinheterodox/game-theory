module

public import NashFacets.Evaluation

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Exception

variable {i j k : I} {f : System I ℝ} {x y : X}


open Filter
open scoped Topology

theorem third (h : j ≠ i) : ∃ k, k ≠ i ∧ j ≠ k ∧ univ = ({i,j,k} : Finset I) := by
  have hall : ∀ a b : I, b ≠ a → ∃ d, d ≠ a ∧ b ≠ d ∧ univ = ({a,b,d} : Finset I) := by
    decide
  exact hall _ _ h

theorem flexibility (hf : Along opp f) (hx : Regular inside f x) (hy : Regular inside f y)
    (hne : x ≠ y) (i : I) :
    ∃ j k : I, ∃ c d : V, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ x j ≠ y j ∧
      form j k c = f i ∧ Surjective (tests j k x y) ∧ Module.finrank ℝ (tests j k x y).ker = 2 ∧
      (∀ᶠ t : ℝ in 𝓝 0, let g := vary f i j k (c + t • d)
        Along opp g ∧ Regular inside g x ∧ Regular inside g y ∧
          (t ≠ 0 → ¬∃ a : ℝ, ∀ z, g i z = a * f i z)) := by
  obtain ⟨j,hj,hd⟩ := different hf hx hy hne i
  obtain ⟨k,hk,hjk,hs⟩ := third hj
  obtain ⟨l,m,n,r,he⟩ := Trio.bilinear_array hf 0 i hjk
  let c : V := ![l,m,n,r]
  have hc : form j k c = f i := by
    funext z
    exact ((Trio.eval_array hf (show Trio.Within univ 0 z by simp [Trio.Within]) hs hjk).trans
      (he _ _)).symm
  have h0 : c ∈ (tests j k x y).ker := by
    apply LinearMap.mem_ker.mpr
    change (form j k c x,form j k c y) = (0,0)
    rw [hc,show f i x = 0 from hx.1.1 i,show f i y = 0 from hy.1.1 i]
  obtain ⟨d,h1,h2⟩ := alternative hd k c
  refine ⟨j,k,c,d,hj,hk,hjk,hd,hc,(dimension hd k).1,(dimension hd k).2,?_⟩
  have ht : Tendsto (fun t : ℝ => c + t • d) (𝓝 0) (𝓝 c) := by
    simpa using (show Continuous (fun t : ℝ => c + t • d) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (stay hx hc),ht.eventually (stay hy hc)] with t hu hv
  have H := LinearMap.mem_ker.mp ((tests j k x y).ker.add_mem h0
    ((tests j k x y).ker.smul_mem t h1))
  refine ⟨?_,hu (congrArg Prod.fst H),hv (congrArg Prod.snd H),?_⟩
  · intro u
    by_cases hur : u = i
    · simpa [vary,hur] using form_fits hj hk hjk (c + t • d)
    · simpa [vary,hur] using hf u
  · rintro hn ⟨a,ha⟩
    have hcmp : a • c = c + t • d := by
      apply unique_coeffs hjk
      funext z
      have HH := ha z
      simp only [vary,update_self,← hc] at HH
      rw [HH]
      simp [form,payoff]
      ring
    let U := Submodule.span ℝ ({c} : Set V)
    have hmem : c ∈ U := Submodule.subset_span (by simp)
    exact h2 ((U.smul_mem_iff hn).mp ((U.add_mem_iff_right hmem).mp
      (Submodule.mem_span_singleton.mpr ⟨a,hcmp⟩)))

end Exception

end NashFacets
