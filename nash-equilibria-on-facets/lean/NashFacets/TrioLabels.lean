module

public import NashFacets.CubeFaces

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace SplitFive

open Equiv

abbrev I := Fin 5

def block (i : I) : Bool := decide (2 ≤ i.val)

variable {g : Factors block}

def forward : Perm I := swap 0 1 * swap 2 3 * swap 3 4
def back : Perm I := swap 0 1 * swap 3 4 * swap 2 3

def atFace (i : I) : Perm I :=
  swap 0 1 * (if i = 2 then swap 3 4 else if i = 3 then swap 2 4 else swap 2 3)

theorem labels (h : Full inside g.game) :
    ∃ p, Trio.Both (fiber block true) p g.game ∧
      ∀ i ∈ fiber block true, ∀ b, Full (facet i b) g.game →
        Trio.Occupied (fiber block true) p g.game i b := by
  have hp : FreePerm forward := by unfold FreePerm; decide
  have hq : FreePerm back := by unfold FreePerm; decide
  have he : block ∘ forward = block := by funext i; fin_cases i <;> rfl
  have he' : block ∘ back = block := by funext i; fin_cases i <;> rfl
  obtain ⟨x,hx⟩ := Factors.saturate h (inside_perm.mpr hp)
  obtain ⟨y,hy⟩ := Factors.saturate h (inside_perm.mpr hq)
  have ne : forward ≠ back := fun e => (by decide : forward 2 ≠ back 2) (congrArg (· 2) e)
  refine ⟨x,⟨x,y,hx.localize true he (fun _ _ => rfl),
    hy.localize true he' (hy.same_outside hx true he' he ?_),hx.different hy he he' ne⟩,?_⟩
  · intro r hr
    fin_cases r <;> first | exact ⟨rfl,rfl⟩ | exact (hr rfl).elim
  · intro i hi b hb
    have H : ∀ i ∈ fiber block true, FacetPerm i (atFace i) := by unfold FacetPerm; decide
    obtain ⟨z,hz⟩ := Factors.saturate hb (facet_perm.mpr (H i hi))
    have he'' : block ∘ atFace i = block := by
      funext r
      fin_cases i <;> fin_cases r <;> rfl
    refine ⟨z,hz.localize true he'' (hz.same_outside hx true he'' he ?_)⟩
    intro r hr
    have ne' : r ≠ i := fun e => hr (e.symm ▸ mem_fiber.mp hi)
    refine ⟨by simp [facet,inside,ne'],?_⟩
    fin_cases r <;> first | exact (hr rfl).elim | (fin_cases i <;> rfl)

end SplitFive

end NashFacets
