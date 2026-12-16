module

public import NashFacets.Tally

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Trio

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {i j k : ι} {x y p : Profile ι ℝ} {S : Finset ι} {f : System ι ℝ}
    {s : Face ι} {b : Bool}

theorem entire (hf : Along opp f) (h : Regular s f x) :
    Local univ 0 s f x := by
  obtain ⟨σ,hσ⟩ := h.pivot hf
  exact ⟨by simp [Within],h,σ,hσ,fun _ _ => mem_univ _⟩

theorem cube_faces {F : System (Fin 3) ℝ} (hf : Along opp F)
    (h : Full inside F) :
    let a := sides 0 F
    let d := sides 1 F
    let e := sides 2 F
    a+d+e ≤ 4 ∧ (a+d+e = 4 →
      (a=2 ∧ d=2 ∧ e=0) ∨ (a=2 ∧ d=0 ∧ e=2) ∨ (a=0 ∧ d=2 ∧ e=2)) := by
  have ha : Attains inside F 2 := by
    rw [Full,mixers_inside,card_univ] at h
    exact h
  obtain ⟨q,hq,hr⟩ := ha
  have hd : Both univ 0 F :=
    ⟨q 0,q 1,entire hf (hr 0),entire hf (hr 1),hq.ne (by decide)⟩
  let P := fun i b => 0 < count (facet i b) F
  have hp (i) (_ : i ∈ univ) (b) (hb : P i b) : Occupied univ 0 F i b := by
    obtain ⟨p,_,hreg⟩ := count_attains hf (facet i b)
    exact ⟨_,entire hf (hreg ⟨0,hb⟩)⟩
  have he (i) : tally (P i) = sides i F := by
    have hl (b) : count (facet i b) F ≤ 1 := by
      have H := (count_attains hf (facet i b)).bound hf
      rw [facet_size] at H
      exact H
    unfold tally sides P
    have hl₀ := hl false
    have hl₁ := hl true
    split <;> split <;> omega
  simpa only [he] using bound (i:=0) (j:=1) (k:=2) (by decide)
    (by decide) (by decide) (by decide) hf hd P hp

end Trio

end NashFacets
