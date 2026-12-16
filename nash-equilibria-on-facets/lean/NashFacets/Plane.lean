module

public import NashFacets.Edges

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


omit [Fintype ι] in
theorem plane_conflict {i k : ι} (hik : i ≠ k) {H L : Profile ι ℝ → ℝ}
    (hH : Multi H) (hL : Multi L)
    (eH : ∀ a b : Profile ι ℝ, a i = b i → a k = b k → H a = H b)
    (eL : ∀ a b : Profile ι ℝ, a k = b k → L a = L b)
    {x y w z : Profile ι ℝ}
    (hx : x i = 0) (hy : y i = 1)
    (hu : x k ∈ Set.Ioo (0:ℝ) 1) (hv : y k ∈ Set.Ioo (0:ℝ) 1)
    (h0 : H x = 0) (h1 : H y = 0) (hs : L x * L y < 0)
    (he : w k = 0 ∨ w k = 1) (hw : w i ∈ Set.Ioo (0:ℝ) 1)
    (hh : H w = 0) (hn : slope H w i ≠ 0)
    (hr : z i ∈ Set.Ioo (0:ℝ) 1) (ht : L z = 0) (hz : H z = 0) : False := by
  let P (a b : ℝ) := H (update (update w k b) i a)
  let M (b : ℝ) := L (update w k b)
  have hp (v : Profile ι ℝ) : P (v i) (v k) = H v := by
    apply eH
    · rw [update_self]
    · rw [update_of_ne (Ne.symm hik),update_self]
  have hm (v : Profile ι ℝ) : M (v k) = L v := eL _ _ (update_self ..)
  have hb (a : ℝ) : affine (P a) := by
    have eq : P a = fun b => H (update (update w i a) k b) :=
      funext fun b => congrArg H (update_comm (Ne.symm hik) b a w)
    rw [eq]
    exact hH.section_affine _ _
  refine crossing (H := P) (L := M) (fun b => hH.section_affine _ _) hb
    (hL.section_affine _ _) hu hv ?_ ?_ ?_ he hw ((hp _).trans hh) ?_ hr
    ((hm _).trans ht) ((hp _).trans hz)
  · rw [← hx,hp,h0,hx]
  · rw [← hy,hp,h1]
  · rw [hm,hm]; exact hs
  · simpa [P,slope] using hn

end NashFacets
