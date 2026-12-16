module

public import NashFacets.Assigned

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

namespace Factors
variable (g : Factors c)

variable {g} {t : Face ι} {σ τ : Equiv.Perm ι}

theorem Ticket.block (h : g.Ticket s x σ) (h' : g.Ticket t y τ) {b : κ}
    (he : ∀ i, c (σ i) = b ↔ c (τ i) = b)
    (hs : ∀ i, c (σ i) = b → s i = t i ∧ σ i = τ i)
    (j : ι) (hj : c j = b) : x j = y j := by
  refine (slots_sep c (c ∘ σ) s).unique (g.selected_fits h.uses.compat)
    (h.uses.simple h.reg) (slots_sep c (c ∘ τ) t) (g.selected_fits h'.uses.compat)
    (h'.uses.simple h'.reg) b he ?_ j hj
  intro i hi
  obtain ⟨ha,hb⟩ := hs i hi
  refine ⟨?_,?_,(h.code i).trans (hb.trans (h'.code i).symm)⟩
  · simp [slots,allowed,ha,hb]
  · funext z
    simp [selected,equations,ha,hb]

theorem Ticket.unique (h : g.Ticket s x σ) (h' : g.Ticket s y σ) : x = y :=
  funext fun i => h.block h' (fun _ => Iff.rfl) (fun _ _ => ⟨rfl,rfl⟩) i rfl

theorem saturate (h : Full s g.game) (hs : ∀ i, σ i ∈ allowed s i) :
    ∃ x, g.Ticket s x σ := by
  obtain ⟨p,hp,hr⟩ := full_iff_enumerate.mp h
  choose l hl using fun i => ticket (hr i)
  let u : Matchings (allowed s) → Matchings (allowed s) := fun i => ⟨l i,(hl i).moves⟩
  have hi : Injective u := by
    intro i j he
    have he' : l i = l j := congrArg Subtype.val he
    apply hp
    exact (hl i).unique (he'.symm ▸ hl j)
  obtain ⟨i,he⟩ := Finite.surjective_of_injective hi ⟨σ,hs⟩
  have he' : l i = σ := congrArg Subtype.val he
  exact ⟨p i,he' ▸ hl i⟩

theorem allocation_bound {I : Type} [Finite I] {p : I → Profile ι ℝ} (hp : Injective p)
    (ha : Compatible c a s) (hr : ∀ i, Simple (g.selected s a) (p i)) :
    Nat.card I ≤ capacity (slots c a s) :=
  capacity_bound (g.selected_fits ha) hp hr

theorem filled (h : Full s g.game) (_ha : Compatible c a s) :
    ∃ p : Matchings (slots c a s) → Profile ι ℝ, Injective p ∧
      ∀ i, Regular s g.game (p i) ∧ Simple (g.selected s a) (p i) := by
  let M := Matchings (slots c a s)
  choose p hp using fun σ : M => saturate (σ := σ.val) h fun i =>
    (mem_inter.mp (σ.property i)).1
  have eq (σ : M) : c ∘ σ.val = a :=
    funext fun i => (mem_fiber (c := c) (i := σ.val i)).mp (mem_inter.mp (σ.property i)).2
  refine ⟨p,?_,fun i => ⟨(hp i).reg,?_⟩⟩
  · intro i j he
    have h1 := (hp i).code
    have h2 := (hp j).code
    rw [eq i,he] at h1
    rw [eq j] at h2
    exact Subtype.ext (Equiv.ext fun k => (h1 k).symm.trans (h2 k))
  · have hh := (hp i).uses.simple (hp i).reg
    rwa [eq i] at hh

theorem all_combinations (h : Full s g.game) (ha : Compatible c a s)
    (hn : Nonempty (Matchings (slots c a s))) (hx : ∀ i, g.selected s a i x = 0) :
    Regular s g.game x ∧ Simple (g.selected s a) x := by
  obtain ⟨p,hp,hr⟩ := filled h ha
  obtain ⟨i,rfl⟩ := exhaust (g.selected_fits ha) hp (fun i => (hr i).2) rfl hx
  exact hr i

end Factors

end NashFacets
