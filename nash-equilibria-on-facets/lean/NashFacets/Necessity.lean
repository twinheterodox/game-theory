module

public import NashFacets.OneBound
public import NashFacets.Rigidity

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Ordinary

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {q i k : ι} {x y w z : Profile ι ℝ} {f : System ι ℝ}
    {s : Face ι} {b : Bool} {σ τ : Equiv.Perm ι}


theorem facet_full_eq (hf : Along opp f) (h : ∀ b, Full (facet i b) f) :
    sides i f = 2 * numDerangements (Fintype.card ι - 1) := by
  rw [sides,(h false).count_eq hf,(h true).count_eq hf,facet_size,facet_size,two_mul]

theorem necessary (hi : i ≠ k) (hm : 5 ≤ Fintype.card ι)
    (hf : Along opp f) (h : Switch.Four i k f) (q : ι) : ¬ Except q f := by
  intro hp
  let P : Finset ι := {i,k}
  have hc : P.card = 2 := by simp [P,hi]
  have he : total P f = numDerangements (Fintype.card ι) +
      4 * numDerangements (Fintype.card ι - 1) := by
    unfold P
    rw [total,h.1.count_eq hf,mixers_inside,card_univ,sum_pair hi,facet_full_eq hf h.2.1,
      facet_full_eq hf h.2.2]
    omega
  have hu := one_row_bound hp hf P
  rw [hc,he] at hu
  by_cases hq : q ∈ P
  · rw [ite_eq_left hq] at hu
    have h₁ := derangements_pos (Fintype.card ι - 1) (by omega)
    omega
  · have h₃ := derangements_pos (Fintype.card ι - 3) (by omega)
    rw [ite_eq_right hq,erase_eq_of_notMem hq,hc,show Nat.choose 2 2 = 1 by decide] at hu
    omega

theorem five_loss {q i k : Fin 5} {f : System (Fin 5) ℝ} (hi : i ≠ k)
    (hp : Except q f) (hf : Along opp f) : total {i,k} f ≤ 78 := by
  let P : Finset (Fin 5) := {i,k}
  have hc : P.card = 2 := by simp [P,hi]
  have hu := one_row_bound hp hf P
  change total P f ≤ 78
  rw [hc,Fintype.card_fin,show numDerangements 5 = 44 by decide,
    show numDerangements (5-1) = 9 by decide,show numDerangements (5-3) = 1 by decide] at hu
  by_cases hq : q ∈ P
  · rw [ite_eq_left hq] at hu;omega
  · rw [ite_eq_right hq,erase_eq_of_notMem hq,hc,show Nat.choose 2 2 = 1 by decide] at hu
    omega

theorem thresholds_product (b : ι → ℝ) (i : ι) : ProductRow i (thresholds b i) := by
  refine ⟨1,fun _ t => t-b i,fun _ _ t => ?_,fun x => by simp [thresholds,factors]⟩
  unfold mix
  ring

theorem two_special (hi : i ≠ k) (hm : 5 ≤ Fintype.card ι)
    (hf : Along opp f) (h : Switch.Four i k f) :
    ∃ a b, a ≠ b ∧ ¬ ProductRow a (f a) ∧ ¬ ProductRow b (f b) := by
  have he (q : ι) : ∃ a, a ≠ q ∧ ¬ ProductRow a (f a) := by
    have hn := necessary hi hm hf h q
    unfold Except at hn
    push Not at hn
    exact hn
  obtain ⟨a,_,ha⟩ := he i
  obtain ⟨b,hb,hb'⟩ := he a
  exact ⟨a,b,hb.symm,ha,hb'⟩

end Ordinary

end NashFacets
