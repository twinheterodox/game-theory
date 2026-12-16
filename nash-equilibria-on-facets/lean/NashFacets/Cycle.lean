module

public import NashFacets.Exchange

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Ordinary

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {q i k : ι} {x y w z : Profile ι ℝ} {f : System ι ℝ}
    {s : Face ι} {b : Bool} {σ τ : Equiv.Perm ι}


open scoped Classical

def Used (f : System ι ℝ) (s : Face ι) (σ : Equiv.Perm ι) := ∃ x, Pivot s f x σ

def score (f : System ι ℝ) (i : ι) (σ : Equiv.Perm ι) : ℕ :=
  (if Used f (facet i false) σ then 1 else 0) + (if Used f (facet i true) σ then 1 else 0)

theorem count_le (hp : Except q f) (hf : Along opp f) (s : Face ι) :
    count s f ≤ ((permutations s).filter (Used f s)).card := by
  obtain ⟨p,hp',hr⟩ := count_attains hf s
  choose l hl using fun i => (hr i).pivot hf
  have hi : Injective l := fun i j he => hp' ((hl i).equal (he.symm ▸ hl j) hf hp)
  simpa using card_le_card_of_injOn l (s := univ) (t := (permutations s).filter (Used f s))
    (fun i _ => mem_filter.mpr ⟨mem_permutations.mpr (hl i).moves,p i,hl i⟩) hi.injOn

theorem score_bound (f : System ι ℝ) (i : ι) (σ : Equiv.Perm ι) : score f i σ ≤ 2 := by
  unfold score
  split <;> split <;> omega

theorem score_single (hp : Except q f) (hf : Along opp f) (σ : Equiv.Perm ι) :
    score f q σ ≤ 1 := by
  unfold score
  split <;> split <;> try omega
  rename_i hx hy
  exact (exceptional hp hf hx.choose_spec hy.choose_spec).elim

theorem score_side (hp : Except q f) (hf : Along opp f) (i : ι) :
    sides i f ≤ ∑ σ ∈ fixes i, score f i σ := by
  have he : permutations (facet i true) = fixes i := by
    ext σ
    rw [mem_permutations,mem_fixes,facet_perm]
  refine (Nat.add_le_add (count_le hp hf (facet i false)) (count_le hp hf (facet i true))).trans ?_
  rw [he,card_filter,card_filter]
  unfold score
  rw [sum_add_distrib]
  exact le_rfl

abbrev Token (ι : Type) := Σ _ : ι, Equiv.Perm ι

def pool (P : Finset ι) : Finset (Token ι) := P.sigma fixes

def paired (q : ι) (P : Finset ι) (a : Token ι) :=
  a.2 q ∈ P ∧ Exchange q a.1 (a.2 q) a.2

def turn (q : ι) (P : Finset ι) (a : Token ι) : Token ι :=
  if paired q P a then ⟨a.2 q, mirror a.1 (a.2 q) a.2⟩ else a

def insertRow (q : ι) (a : Token ι) := extendAt a.1 (a.2 q) a.2

def missing (q : ι) (P : Finset ι) (f : System ι ℝ) (a : Token ι) :=
  paired q P a ∧ ¬ Used f inside (insertRow q a)

def cost (q : ι) (P : Finset ι) (a : Token ι) : ℕ :=
  (if a.1 = q then 1 else 0) + (if paired q P a then 1 else 0)

variable {P : Finset ι} {a : Token ι}

theorem paired_turn (ha : a ∈ pool P) (h : paired q P a) : paired q P (turn q P a) := by
  rw [turn,ite_eq_left h]
  unfold paired
  simp only [h.2.flip.out]
  exact ⟨(mem_sigma.mp ha).1,h.2.flip⟩

theorem turn_properties (q : ι) (ha : a ∈ pool P) :
    turn q P a ∈ pool P ∧ turn q P (turn q P a) = a := by
  by_cases h : paired q P a
  · have ht := paired_turn ha h
    refine ⟨mem_sigma.mpr ⟨?_,mem_fixes.mpr ht.2.fixed⟩,?_⟩
    · rw [turn,ite_eq_left h]; exact h.1
    · rw [turn,ite_eq_left ht]
      simp only [turn,ite_eq_left h]
      simp only [h.2.flip.out,mirror_inv]
  · simp [turn,h,ha]

theorem sum_turn (q : ι) (P : Finset ι) (g : Token ι → ℕ) :
    ∑ t ∈ pool P, g (turn q P t) = ∑ t ∈ pool P, g t :=
  sum_bij' (fun t _ => turn q P t) (fun t _ => turn q P t)
    (fun _ ht => (turn_properties q ht).1) (fun _ ht => (turn_properties q ht).1)
    (fun _ ht => (turn_properties q ht).2) (fun _ ht => (turn_properties q ht).2) (fun _ _ => rfl)

end Ordinary

end NashFacets
