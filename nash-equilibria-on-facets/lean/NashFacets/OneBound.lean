module

public import NashFacets.Account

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

theorem paired_sum (P : Finset ι) (q i : ι) (hi : q ≠ i) :
    ∑ σ ∈ fixes i, (if paired q P ⟨i,σ⟩ then 1 else 0 : ℕ) =
      ((P.erase q).erase i).card * numDerangements (Fintype.card ι - 3) := by
  let K := (P.erase q).erase i
  have aux (σ : Equiv.Perm ι) : (if paired q P ⟨i,σ⟩ then 1 else 0 : ℕ) =
      ∑ k ∈ K, if Exchange q i k σ then 1 else 0 := by
    by_cases hp : σ q ∈ P
    · rw [sum_eq_single (σ q)]
      · simp [paired,hp]
      · intro k _ hk
        exact ite_eq_right fun h => hk h.out.symm
      · intro h
        exact ite_eq_right fun he => h (mem_erase.mpr ⟨he.ki,mem_erase.mpr ⟨he.kq,hp⟩⟩)
    · rw [sum_eq_zero]
      · simp [paired,hp]
      · intro k hk
        exact ite_eq_right (fun (he : Exchange q i k σ) => hp (by rw [he.out];exact mem_of_mem_erase (mem_of_mem_erase hk)))
  simp_rw [aux]
  rw [sum_comm]
  have h (k : ι) (hk : k ∈ K) : ∑ σ ∈ fixes i, (if Exchange q i k σ then 1 else 0 : ℕ) =
      numDerangements (Fintype.card ι - 3) := by
    rw [← card_filter]
    exact exchange_card hi (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  rw [sum_congr rfl h,sum_const,smul_eq_mul]

theorem twice_choose (n : ℕ) : n*(n-1) = 2 * n.choose 2 := by
  cases n with
  | zero => decide
  | succ n =>
    simpa [mul_comm] using Nat.add_one_mul_choose_eq n 1

theorem sum_cost (P : Finset ι) (q : ι) :
    ∑ a ∈ pool P, cost q P a =
      (if q ∈ P then numDerangements (Fintype.card ι-1) else 0) +
        2 * (P.erase q).card.choose 2 * numDerangements (Fintype.card ι - 3) := by
  rw [pool,sum_sigma]
  unfold cost
  simp only [sum_add_distrib]
  congr 1
  · change (∑ i ∈ P, ∑ _σ ∈ fixes i, if i = q then (1 : ℕ) else 0) = _
    simp only [sum_const,smul_eq_mul,card_fixes,mul_ite,mul_one,mul_zero,sum_ite_eq']
  · let d := numDerangements (Fintype.card ι - 3)
    let F (i : ι) := ∑ σ ∈ fixes i, (if paired q P ⟨i,σ⟩ then 1 else 0 : ℕ)
    have hz : F q = 0 := sum_eq_zero fun σ _ => ite_eq_right (fun h => h.2.qi rfl)
    have he : ∑ i ∈ P, F i = ∑ i ∈ P.erase q, F i := by
      by_cases hq : q ∈ P
      · rw [← add_sum_erase _ _ hq,hz,zero_add]
      · rw [erase_eq_of_notMem hq]
    have h (i : ι) (hi : i ∈ P.erase q) : F i = ((P.erase q).card - 1) * d := by
      unfold F
      rw [paired_sum P q i (mem_erase.mp hi).1.symm,card_erase_of_mem hi]
    rw [he,sum_congr rfl h,sum_const,smul_eq_mul,← mul_assoc,twice_choose]

theorem one_row_bound (hp : Except q f) (hf : Along opp f) (P : Finset ι) :
    total P f + 2 * (P.erase q).card.choose 2 * numDerangements (Fintype.card ι - 3) ≤
      numDerangements (Fintype.card ι) +
        (2 * P.card - (if q ∈ P then 1 else 0)) * numDerangements (Fintype.card ι - 1) := by
  have h := expense_bound hp hf P
  rw [sum_cost] at h
  rw [Nat.sub_mul]
  by_cases he : q ∈ P <;> simp only [he,ite_true,ite_false,zero_mul,one_mul] at h ⊢ <;> omega

end Ordinary

end NashFacets
