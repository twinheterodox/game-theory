module

public import NashFacets.Mirror

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

namespace Factors
variable (g : Factors c)

variable {g} {i j k : ι} {b : Bool} {σ τ : Equiv.Perm ι}

def Occupied (g : Factors c) (s : Face ι) (σ : Equiv.Perm ι) := ∃ x, g.Ticket s x σ

structure Excess (g : Factors c) (i k : ι) (σ : Equiv.Perm ι) : Prop where
  pair : Pair c i k
  lo : g.Occupied (facet i false) σ
  hi : g.Occupied (facet i true) σ
  across : ∃ b, g.Occupied (facet k b) (mirror i k σ)

def Feasible (g : Factors c) (i : ι) (ρ : Equiv.Perm ι) :=
  ∃ z : Profile ι ℝ, z i ∈ Set.Ioo (0:ℝ) 1 ∧
    ∀ j, c (ρ j) = c i → g.part j (c i) z = 0

theorem Excess.fixes (h : g.Excess i k σ) : FacetPerm i σ :=
  h.lo.choose_spec.facet_perm'

theorem Excess.bad (h : g.Excess i k σ) :
    ¬ g.Feasible i (extendAt i k σ) := by
  obtain ⟨x,hx⟩ := h.lo
  obtain ⟨y,hy⟩ := h.hi
  obtain ⟨b,w,hw⟩ := h.across
  obtain ⟨j,hj,_,_,hm⟩ := h.fixes.preimage h.pair.1
  rintro ⟨z,hz,he⟩
  refine hx.conflict hy hw h.pair hj hm hz (he i ?_) (he j ?_)
  · simp [extendAt,h.fixes.fix,h.pair.eq]
  · simp [extendAt,hj]

theorem Excess.outside (h : g.Excess i k σ) {l : ι} (hl : c l ≠ c i) :
    g.Feasible l (extendAt i k σ) := by
  obtain ⟨x,hx⟩ := h.lo
  refine ⟨x,(hx.reg.mix (fun e => hl (congrArg c e))).1,fun r hr => ?_⟩
  have hr' : c (σ r) = c l := by
    by_cases he : σ r = i
    · simp [extendAt,he,h.pair.eq] at hr
      exact absurd hr.symm hl
    by_cases he' : σ r = k
    · simp [extendAt,he'] at hr
      exact absurd hr.symm hl
    simpa [extendAt,Equiv.swap_apply_of_ne_of_ne he he'] using hr
  have hri : r ≠ i := by
    rintro rfl
    rw [h.fixes.fix] at hr'
    exact hl hr'.symm
  rw [← hr']
  exact hx.part_zero hri

theorem Excess.missing (h : g.Excess i k σ) :
    ¬ g.Occupied inside (extendAt i k σ) := by
  rintro ⟨x,hx⟩
  apply h.bad
  refine ⟨x,hx.reg.inner _,fun j hj => ?_⟩
  rw [← hj]
  exact hx.uses.zero j rfl

theorem Excess.inj (h : g.Excess i k σ) {l m : ι} (h' : g.Excess l m τ)
    (he : extendAt i k σ = extendAt l m τ) : i = l ∧ σ = τ := by
  have hl : c l = c i := by
    by_contra hn
    apply h'.bad
    rw [← he]
    exact h.outside hn
  have hmk : c m = c i := h'.pair.eq.trans hl
  have hil : i = l := by
    rcases (h.pair.2 l).mp hl with e|e
    · exact e.symm
    subst l
    rcases (h.pair.2 m).mp hmk with rfl|e
    · have hh := DFunLike.congr_fun he k
      simp [extendAt,h'.fixes.fix] at hh
      have hs : σ k = k := (Equiv.swap m k).injective
        (hh.trans (Equiv.swap_apply_right m k).symm)
      exact (h.pair.1 ((h.fixes k).mp hs).symm).elim
    · exact (h'.pair.1 e.symm).elim
  subst l
  have hkm : k = m := by simpa [extendAt,h.fixes.fix,h'.fixes.fix] using DFunLike.congr_fun he i
  subst m
  exact ⟨rfl,mul_left_cancel he⟩

end Factors

end NashFacets
