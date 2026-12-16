module

public import NashFacets.Freeze

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Ordinary

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {q i k : ι} {x y w z : Profile ι ℝ} {f : System ι ℝ}
    {s : Face ι} {b : Bool} {σ τ : Equiv.Perm ι}


structure Exchange (q i k : ι) (σ : Equiv.Perm ι) : Prop where
  fixed : FacetPerm i σ
  out : σ q = k
  back : σ k = q
  qi : q ≠ i

section
omit [Fintype ι]
omit [DecidableEq ι] in
theorem Exchange.ki (h : Exchange q i k σ) : k ≠ i := by
  rw [← h.out];exact h.fixed.ne h.qi

omit [DecidableEq ι] in
theorem Exchange.kq (h : Exchange q i k σ) : k ≠ q :=
  fun e => h.qi ((h.fixed q).mp (h.out.trans e))

theorem Exchange.flip (h : Exchange q i k σ) : Exchange q k i (mirror i k σ) := by
  refine ⟨h.fixed.flip k,?_,?_,h.kq.symm⟩
  · simp [mirror,Equiv.swap_apply_of_ne_of_ne h.qi h.kq.symm,h.out]
  · simp [mirror,h.back,Equiv.swap_apply_of_ne_of_ne h.qi h.kq.symm]

theorem Exchange.extOut (h : Exchange q i k σ) : extendAt i k σ q = i := by
  simp [extendAt,h.out]
end

theorem conflict (hp : Except q f) (hf : Along opp f) (h : Exchange q i k σ)
    (hx : Pivot (facet i false) f x σ) (hy : Pivot (facet i true) f y σ)
    (hw : Pivot (facet k b) f w (mirror i k σ)) (hz : Pivot inside f z (extendAt i k σ)) :
    False := by
  apply frozen_conflict h.ki.symm hf hx.reg hy.reg hw.reg hz.reg h.qi h.kq.symm
  · intro r ri rk
    obtain ⟨a,rfl⟩ := σ.surjective r
    have ai : a ≠ i := fun e => ri ((congrArg σ e).trans h.fixed.fix)
    have aq : a ≠ q := fun e => rk ((congrArg σ e).trans h.out)
    exact hx.pin hy (by simp [facet,ai]) (by simp [facet,ai]) rfl (hp _ aq)
  · intro r ri rk rq
    obtain ⟨a,rfl⟩ := σ.surjective r
    have ai : a ≠ i := fun e => ri ((congrArg σ e).trans h.fixed.fix)
    have aq : a ≠ q := fun e => rk ((congrArg σ e).trans h.out)
    have ak : a ≠ k := fun e => rq ((congrArg σ e).trans h.back)
    exact hx.pin hw (by simp [facet,ai]) (by simp [facet,ak])
      (by simp [mirror,Equiv.swap_apply_of_ne_of_ne ai ak,Equiv.swap_apply_of_ne_of_ne ri rk])
      (hp _ aq)
  · intro r ri rk
    obtain ⟨a,rfl⟩ := σ.surjective r
    have ai : a ≠ i := fun e => ri ((congrArg σ e).trans h.fixed.fix)
    have aq : a ≠ q := fun e => rk ((congrArg σ e).trans h.out)
    exact hx.pin hz (by simp [facet,ai]) rfl
      (by simp [extendAt,Equiv.swap_apply_of_ne_of_ne ri rk]) (hp _ aq)
  · rw [← h.flip.out]
    exact (hw.active (show facet k b q = none by simp [facet,h.kq.symm])).2.1

theorem exceptional (hp : Except q f) (hf : Along opp f)
    (hx : Pivot (facet q false) f x σ) (hy : Pivot (facet q true) f y σ) : False := by
  have he : f q x = f q y := by
    apply (hf q).congr
    intro r hr
    obtain ⟨a,rfl⟩ := σ.surjective r
    have aq : a ≠ q := fun e => (mem_erase.mp hr).1
      ((congrArg σ e).trans (facet_perm.mp hx.moves).fix)
    exact hx.pin hy (by simp [facet,aq]) (by simp [facet,aq]) rfl (hp _ aq)
  exact (hx.reg.lo.trans hy.reg.hi).ne he

end Ordinary

end NashFacets
