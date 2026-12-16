module

public import NashFacets.Charge

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

namespace Factors
variable (g : Factors c)

open scoped Classical

def live (g : Factors c) (s : Face ι) := (permutations s).filter (g.Occupied s)

def pays (g : Factors c) (i : ι) (σ : Equiv.Perm ι) : Prop := ∃ k, g.Excess i k σ

def losses (g : Factors c) (i : ι) := (fixes i).filter (g.pays i)

theorem count_live (s : Face ι) : count s g.game ≤ (g.live s).card := by
  obtain ⟨p,hp,hr⟩ := count_attains g.along s
  choose l hl using fun i => ticket (hr i)
  have hi : Injective l := by
    intro i j he
    exact hp ((hl i).unique (he.symm ▸ hl j))
  have ho (i) : l i ∈ g.live s := mem_filter.mpr
    ⟨mem_permutations.mpr (hl i).moves,p i,hl i⟩
  simpa using card_le_card_of_injOn l (s := univ) (t := g.live s)
    (fun i _ => ho i) hi.injOn

theorem interior_loss (P : Finset ι) :
    count inside g.game + ∑ i ∈ P, (g.losses i).card ≤ numDerangements (Fintype.card ι) := by
  let U := permutations (inside : Face ι)
  let M := U.filter (fun σ => ¬ g.Occupied inside σ)
  let D := P.sigma g.losses
  have he (a : ↥D) : ∃ k, g.Excess a.val.1 k a.val.2 :=
    (mem_filter.mp (mem_sigma.mp a.property).2).2
  choose k hk using he
  let f (a : ↥D) := extendAt a.val.1 (k a) a.val.2
  have hf (a : ↥D) : f a ∈ M :=
    mem_filter.mpr ⟨mem_permutations.mpr (inside_perm.mpr
      ((hk a).fixes.extend (hk a).pair.1)),(hk a).missing⟩
  have hi : Injective f := by
    rintro ⟨⟨i,σ⟩,ha⟩ ⟨⟨j,τ⟩,hb⟩ h
    have he := (hk ⟨⟨i,σ⟩,ha⟩).inj (hk ⟨⟨j,τ⟩,hb⟩) h
    obtain ⟨rfl,rfl⟩ : i = j ∧ σ = τ := he
    rfl
  have hle := card_le_card_of_injOn f (s := univ) (t := M) (fun a _ => hf a) hi.injOn
  rw [card_univ,Fintype.card_coe] at hle
  change (P.sigma g.losses).card ≤ M.card at hle
  rw [card_sigma] at hle
  have hall : (g.live inside).card + M.card = U.card :=
    card_filter_add_card_filter_not _
  rw [show U.card = _ from card_permutations _,mixers_inside,card_univ] at hall
  exact (Nat.add_le_add (g.count_live _) hle).trans hall.le

def score (g : Factors c) (i : ι) (σ : Equiv.Perm ι) : ℕ :=
  (if g.Occupied (facet i false) σ then 1 else 0) +
  (if g.Occupied (facet i true) σ then 1 else 0)

theorem side_score (i : ι) : sides i g.game ≤ ∑ σ ∈ fixes i, g.score i σ := by
  have he : permutations (facet i true) = fixes i := by
    ext σ
    rw [mem_permutations,mem_fixes,facet_perm]
  refine (Nat.add_le_add (g.count_live (facet i false)) (g.count_live (facet i true))).trans ?_
  unfold live
  rw [he,card_filter,card_filter]
  unfold score
  rw [sum_add_distrib]
  exact le_rfl

theorem single_score {i : ι} (h : Single c i) : sides i g.game ≤
    numDerangements (Fintype.card ι - 1) := by
  refine (g.side_score i).trans ?_
  have he (σ : Equiv.Perm ι) (_ : σ ∈ fixes i) : g.score i σ ≤ 1 := by
    unfold score
    split <;> split <;> try omega
    rename_i h0 h1
    exact (h0.choose_spec.singleton h1.choose_spec h).elim
  simpa using sum_le_sum he

end Factors

end NashFacets
