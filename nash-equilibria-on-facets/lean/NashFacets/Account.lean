module

public import NashFacets.Deficit

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Ordinary

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {q i k : ι} {x y w z : Profile ι ℝ} {f : System ι ℝ}
    {s : Face ι} {b : Bool} {σ τ : Equiv.Perm ι}

open scoped Classical
variable {P : Finset ι} {a : Token ι}

theorem expense_bound (hp : Except q f) (hf : Along opp f) (P : Finset ι) :
    total P f + (∑ a ∈ pool P, cost q P a) ≤
      numDerangements (Fintype.card ι) + 2 * P.card * numDerangements (Fintype.card ι - 1) := by
  let A (a : Token ι) := hit f a + cost q P a
  let B (a : Token ι) := 2 + debit q P f a
  have h : ∑ a ∈ pool P, (A a + A (turn q P a)) ≤ ∑ a ∈ pool P, (B a + B (turn q P a)) :=
    sum_le_sum fun _ ha => cost_bound hp hf ha
  rw [sum_add_distrib (f := A),sum_add_distrib (f := B),sum_turn q P A,sum_turn q P B] at h
  have hle : ∑ a ∈ pool P, A a ≤ ∑ a ∈ pool P, B a := by omega
  have hs : ∑ i ∈ P, sides i f ≤ ∑ a ∈ pool P, hit f a := by
    rw [pool,sum_sigma]
    exact sum_le_sum fun i _ => score_side hp hf i
  have he : (pool P).card * 2 = 2 * P.card * numDerangements (Fintype.card ι - 1) := by
    simp [pool,card_sigma,mul_assoc,mul_comm,mul_left_comm]
  unfold A B at hle
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,he] at hle
  have hd := deficits P hp hf
  rw [card_filter] at hd
  unfold debit at hle
  unfold total
  omega

def triple (q i k : ι) : Face ι := fun j => if j ∈ ({i,k,q} : Finset ι) then some false else none

theorem triple_iff (q i k : ι) (σ : Equiv.Perm ι) :
    σ ∈ permutations (triple q i k) ↔ ∀ j, σ j = j ↔ (j = i ∨ j = k ∨ j = q) := by
  rw [mem_permutations,allowed_iff]
  simp [triple]
  grind

theorem triple_card (hq : q ≠ i) (hk : k ≠ q) (hi : k ≠ i) :
    (permutations (triple q i k)).card = numDerangements (Fintype.card ι - 3) := by
  have he : mixers (triple q i k) = ({i,k,q} : Finset ι)ᶜ := by
    ext r; simp [triple]
  rw [card_permutations,he,card_compl]
  simp [hq.symm,hk,hi.symm]

theorem cut (h : Exchange q i k σ) : σ * Equiv.swap q k ∈ permutations (triple q i k) := by
  rw [triple_iff]
  intro j
  by_cases hj : j = q
  · simp [hj,h.back]
  by_cases hj' : j = k
  · simp [hj',h.out]
  simp [Equiv.swap_apply_of_ne_of_ne hj hj',h.fixed _,hj,hj']

theorem join_triple (hq : q ≠ i) (hk : k ≠ q) (hi : k ≠ i)
    (h : σ ∈ permutations (triple q i k)) : Exchange q i k (σ * Equiv.swap q k) := by
  rw [triple_iff] at h
  have he : σ q = q := (h q).mpr (.inr (.inr rfl))
  have he' : σ k = k := (h k).mpr (.inr (.inl rfl))
  refine ⟨?_,by simp [he'],by simp [he],hq⟩
  intro j
  by_cases hj : j = q
  · simp [hj,he',hk,hq]
  by_cases hj' : j = k
  · simp [hj',he,hk.symm,hi]
  simp [Equiv.swap_apply_of_ne_of_ne hj hj',h _,hj,hj']

theorem exchange_card (hq : q ≠ i) (hk : k ≠ q) (hi : k ≠ i) :
    ((fixes i).filter (Exchange q i k)).card = numDerangements (Fintype.card ι - 3) := by
  rw [← triple_card hq hk hi]
  refine card_bij' (fun σ _ => σ * Equiv.swap q k) (fun σ _ => σ * Equiv.swap q k)
    (fun _ h => cut (mem_filter.mp h).2) ?_
    (fun _ _ => by simp [mul_assoc]) (fun _ _ => by simp [mul_assoc])
  intro σ h
  have hh := join_triple hq hk hi h
  exact mem_filter.mpr ⟨mem_fixes.mpr hh.fixed,hh⟩

end Ordinary

end NashFacets
