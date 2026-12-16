module

public import NashFacets.PairScore

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

namespace Factors
variable (g : Factors c)

open scoped Classical

def Paired (c : ι → κ) (P : Finset ι) (i : ι) := ∃ k ∈ P, Pair c i k

def mate (c : ι → κ) (P : Finset ι) (i : ι) :=
  if h : Paired c P i then h.choose else i

def rebate (c : ι → κ) (P : Finset ι) (i : ι) (d : ℕ) :=
  (if Single c i then d else 0) + (if Paired c P i then d else 0)

section
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Pair.unique {i k l : ι} (h : Pair c i k) (h' : Pair c i l) : k = l :=
  ((h'.2 _).mp h.eq).resolve_left (Ne.symm h.1)

theorem Pair.mate_eq {i k : ι} {P : Finset ι} (h : Pair c i k) (hk : k ∈ P) :
    mate c P i = k := by
  have h' : Paired c P i := ⟨k,hk,h⟩
  rw [mate,dite_eq_left h']
  exact h'.choose_spec.2.unique h

theorem Pair.rebate_eq {i k : ι} {P : Finset ι} (h : Pair c i k) (hk : k ∈ P) (d : ℕ) :
    rebate c P i d = d := by
  have h' : Paired c P i := ⟨k,hk,h⟩
  have hs : ¬Single c i := fun e => h.1 (e k h.eq).symm
  simp [rebate,h',hs]

theorem mate_sum (c : ι → κ) (P : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ P, f (mate c P i) = ∑ i ∈ P, f i := by
  have h (i : ι) (hi : i ∈ P) : mate c P i ∈ P ∧ mate c P (mate c P i) = i := by
    by_cases hp : Paired c P i
    · obtain ⟨k,hk,hp⟩ := hp
      rw [hp.mate_eq hk,hp.symm.mate_eq hi]
      exact ⟨hk,rfl⟩
    · simp [mate,hp,hi]
  exact sum_bij' (fun i _ => mate c P i) (fun i _ => mate c P i) (fun i hi => (h i hi).1)
    (fun i hi => (h i hi).1) (fun i hi => (h i hi).2) (fun i hi => (h i hi).2) (fun _ _ => rfl)
end

theorem sides_le (i : ι) : sides i g.game ≤ 2 * numDerangements (Fintype.card ι - 1) := by
  have h := fun b => (count_attains g.along (facet i b)).bound g.along
  simpa only [sides, two_mul, facet_size] using Nat.add_le_add (h false) (h true)

theorem expense (P : Finset ι) {i : ι} (hi : i ∈ P) :
    let d := numDerangements (Fintype.card ι - 1)
    let k := mate c P i
    (sides i g.game + rebate c P i d) + (sides k g.game + rebate c P k d) ≤
    (2*d + (g.losses i).card) + (2*d + (g.losses k).card) := by
  dsimp only
  by_cases hp : Paired c P i
  · obtain ⟨k,hk,hp⟩ := hp
    rw [hp.mate_eq hk,hp.rebate_eq hk,hp.symm.rebate_eq hi]
    have h := g.pair_score hp
    omega
  · have hm : mate c P i = i := by simp [mate,hp]
    rw [hm]
    by_cases hs : Single c i
    · have h := g.single_score hs
      simp only [rebate,hs,hp,ite_true,ite_false]
      omega
    · have h := g.sides_le i
      simp only [rebate,hs,hp,ite_false]
      omega

theorem expense_sum (P : Finset ι) :
    let d := numDerangements (Fintype.card ι - 1)
    (∑ i ∈ P, sides i g.game) + ∑ i ∈ P, rebate c P i d ≤
      P.card * (2*d) + ∑ i ∈ P, (g.losses i).card := by
  let d := numDerangements (Fintype.card ι - 1)
  let F (i : ι) := sides i g.game + rebate c P i d
  let G (i : ι) := 2*d + (g.losses i).card
  have he : ∑ i ∈ P, (F i + F (mate c P i)) ≤ ∑ i ∈ P, (G i + G (mate c P i)) :=
    sum_le_sum fun i hi => g.expense P hi
  rw [sum_add_distrib (f := F),sum_add_distrib (f := G),mate_sum c P F,mate_sum c P G] at he
  have h : ∑ i ∈ P, F i ≤ ∑ i ∈ P, G i := by omega
  simpa only [F,G,sum_add_distrib,sum_const,smul_eq_mul,d] using h

end Factors

end NashFacets
