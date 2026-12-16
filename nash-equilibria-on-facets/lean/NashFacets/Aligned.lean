module

public import NashFacets.Obstruction

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

namespace Factors
variable (g : Factors c)

open Trio
variable {g} {σ τ : Equiv.Perm ι} {t : Face ι}

theorem Ticket.different (h : g.Ticket s x σ) (h' : g.Ticket s y τ)
    (he : c ∘ σ = c) (he' : c ∘ τ = c) (hne : σ ≠ τ) : x ≠ y := by
  rintro rfl
  have h₁ := h.code
  have h₂ := h'.code
  rw [he] at h₁
  rw [he'] at h₂
  exact hne (Equiv.ext fun i => (h₁ i).symm.trans (h₂ i))

theorem Ticket.localize (h : g.Ticket s x σ) (b : κ)
    (he : c ∘ σ = c) {p : Profile ι ℝ} (hp : Within (fiber c b) p x) :
    Local (fiber c b) p s g.game x := by
  obtain ⟨τ,hτ⟩ := h.reg.pivot g.along
  refine ⟨hp,h.reg,τ,hτ,?_⟩
  intro r hr
  by_cases hs : s r = none
  · have hy := h.uses
    rw [he] at hy
    by_contra hn
    have hv : τ r ∉ slots c c s r := by
      intro hm
      apply hn
      simpa only [mem_fiber.mp hr] using (mem_inter.mp hm).2
    have hd := hy.derivative r hs (Pi.single (τ r) 1)
    have hz := (g.selected_fits hy.compat r).slope_zero (x := x) hv
    apply hτ.slope_ne r
    simpa [diffRow,Pi.single_apply,hz] using hd
  · have hfix : τ r = r := by simpa [allowed,hs] using hτ.moves r
    rwa [hfix]

theorem Ticket.same_outside (h : g.Ticket s x σ) (h' : g.Ticket t y τ)
    (b : κ) (he : c ∘ σ = c) (he' : c ∘ τ = c)
    (hh : ∀ r, c r ≠ b → s r = t r ∧ σ r = τ r) : Within (fiber c b) y x := by
  intro i hi
  have hx (r : ι) : c (σ r) = c r := congrFun he r
  have hy (r : ι) : c (τ r) = c r := congrFun he' r
  refine h.block h' (b := c i) (by simp [hx,hy]) ?_ i rfl
  intro r hr
  rw [hx] at hr
  exact hh r (fun hu => hi (mem_fiber.mpr (hr.symm.trans hu)))

end Factors

end NashFacets
