module

public import NashFacets.Plane

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

namespace Factors
variable (g : Factors c)

variable {g} {i j k : ι} {b : Bool} {σ τ : Equiv.Perm ι}

def Single (c : ι → κ) (i : ι) := ∀ j, c j = c i → j = i
def Pair (c : ι → κ) (i k : ι) := i ≠ k ∧ ∀ j, c j = c i ↔ j = i ∨ j = k

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem Pair.eq (h : Pair c i k) : c k = c i := (h.2 k).mpr (Or.inr rfl)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem Pair.symm (h : Pair c i k) : Pair c k i := by
  refine ⟨Ne.symm h.1,fun j => ?_⟩
  rw [h.eq,h.2,or_comm]

theorem Ticket.facet_perm' (h : g.Ticket (facet i b) x σ) : FacetPerm i σ :=
  facet_perm.mp h.moves

theorem Ticket.agree (h : g.Ticket (facet i false) x σ) (h' : g.Ticket (facet i true) y σ)
    (k : ι) (hk : c k ≠ c i) : x k = y k := by
  refine h.block h' (b := c k) (fun _ => Iff.rfl) ?_ k rfl
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    rw [h.facet_perm'.fix] at hj
    exact hk hj.symm
  exact ⟨by simp [facet,hji],rfl⟩

theorem Ticket.singleton (h : g.Ticket (facet i false) x σ) (h' : g.Ticket (facet i true) y σ)
    (hS : Single c i) : False := by
  have he : g.game i x = g.game i y := by
    apply (g.along i).congr
    intro j hj
    exact h.agree h' j (fun e => (mem_erase.mp hj).1 (hS _ e))
  exact (h.reg.lo.trans h'.reg.hi).ne he

theorem Ticket.change (h : g.Ticket (facet i false) x σ) (h' : g.Ticket (facet i true) y σ) :
    g.part i (c i) x * g.part i (c i) y < 0 := by
  have he : g.rest i (c i) x = g.rest i (c i) y := by
    apply prod_congr rfl
    intro r hr
    apply (g.respects i r).congr
    intro j hj
    exact h.agree h' j ((mem_fiber.mp (mem_erase.mp hj).2).trans_ne (mem_erase.mp hr).1)
  apply neg_of_mul_neg_left _ (sq_nonneg (g.rest i (c i) y))
  have hv := mul_neg_of_neg_of_pos h.reg.lo h'.reg.hi
  rw [g.eq_mul i (c i),g.eq_mul i (c i),he] at hv
  convert hv using 1
  ring

theorem Ticket.part_zero (h : g.Ticket (facet i b) x σ) (hj : j ≠ i) :
    g.part j (c (σ j)) x = 0 := h.uses.zero j (by simp [facet,hj])

theorem Ticket.transverse (h : g.Ticket (facet k b) x τ)
    (hp : Pair c i k) (he : τ j = i) : slope (g.part j (c i)) x i ≠ 0 := by
  have hj : j ≠ k := by
    rintro rfl
    exact hp.1 (he.symm.trans h.facet_perm'.fix)
  have hf := g.selected_fits h.uses.compat
  have hforce (r : ι) (hr : i ∈ slots c (c ∘ τ) (facet k b) r) : r = j := by
    have hh : c i = c (τ r) := mem_fiber.mp (mem_inter.mp hr).2
    rcases (hp.2 _).mp hh.symm with hu|hu
    · exact τ.injective (hu.trans he.symm)
    · have e := τ.injective (hu.trans h.facet_perm'.fix.symm)
      subst r
      have hm := (mem_inter.mp hr).1
      simp [allowed,facet,hp.1] at hm
  have hv := (h.uses.simple h.reg).forced hf hforce
  simpa [slope,selected,equations,facet,hj,he] using hv


theorem Ticket.conflict (h : g.Ticket (facet i false) x σ) (h' : g.Ticket (facet i true) y σ)
    {w : Profile ι ℝ} (hh : g.Ticket (facet k b) w τ)
    (hp : Pair c i k) (he : σ j = k) (ht : τ j = i)
    {z : Profile ι ℝ} (hz : z i ∈ Set.Ioo (0:ℝ) 1)
    (hl : g.part i (c i) z = 0) (hr : g.part j (c i) z = 0) : False := by
  have hj : j ≠ i := by
    rintro rfl
    exact hp.1 (h.facet_perm'.fix.symm.trans he)
  have hj' : j ≠ k := by
    rintro rfl
    exact hp.1 (ht.symm.trans hh.facet_perm'.fix)
  refine plane_conflict hp.1 (g.respects j (c i)).1 (g.respects i (c i)).1 ?_ ?_
    h.reg.fixed h'.reg.fixed (h.reg.mix (Ne.symm hp.1)).1 (h'.reg.mix (Ne.symm hp.1)).1
    ?_ ?_ (h.change h') ?_ (hh.reg.mix hp.1).1 ?_ (hh.transverse hp ht) hz hl hr
  · intro u v hi hk
    apply (g.respects _ _).congr
    intro l hmem
    rcases (hp.2 l).mp (mem_fiber.mp (mem_erase.mp hmem).2) with rfl|rfl <;> assumption
  · intro u v hk
    apply (g.respects _ _).congr
    intro l hmem
    have hm := mem_erase.mp hmem
    rw [((hp.2 l).mp (mem_fiber.mp hm.2)).resolve_left hm.1,hk]
  · simpa [he,hp.eq] using h.part_zero hj
  · simpa [he,hp.eq] using h'.part_zero hj
  · rw [hh.reg.fixed]
    cases b <;> simp [action]
  · simpa [ht] using hh.part_zero hj'

end Factors

end NashFacets
