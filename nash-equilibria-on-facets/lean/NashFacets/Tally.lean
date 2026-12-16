module

public import NashFacets.Aligned
public import NashFacets.PairBound

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

open scoped Classical

def tally (P : Bool → Prop) : ℕ := (if P false then 1 else 0) + (if P true then 1 else 0)

theorem tally_le (P : Bool → Prop) : tally P ≤ 2 := by
  unfold tally
  split <;> split <;> decide

theorem tally_all {P : Bool → Prop} (h : tally P = 2) : ∀ b, P b := by
  unfold tally at h
  split at h <;> split at h <;> first | omega | (intro b; cases b <;> assumption)

theorem tally_some {P : Bool → Prop} (h : 0 < tally P) : ∃ b, P b := by
  by_contra! he
  simp [tally,he] at h

namespace Trio

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {i j k : ι} {x y p : Profile ι ℝ} {S : Finset ι} {f : System ι ℝ}
    {s : Face ι} {b : Bool}

theorem bound (hs : S = {i,j,k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hf : Along opp f) (h : Both S p f) (P : ι → Bool → Prop)
    (hP : ∀ r ∈ S, ∀ b, P r b → Occupied S p f r b) :
    let a := tally (P i)
    let d := tally (P j)
    let e := tally (P k)
    a+d+e ≤ 4 ∧ (a+d+e = 4 →
      (a=2 ∧ d=2 ∧ e=0) ∨ (a=2 ∧ d=0 ∧ e=2) ∨ (a=0 ∧ d=2 ∧ e=2)) := by
  have all (r) (hr : r ∈ S) (ht : tally (P r) = 2) (b) := hP r hr b (tally_all ht b)
  have some' (r) (hr : r ∈ S) (ht : 0 < tally (P r)) : ∃ b, Occupied S p f r b := by
    obtain ⟨b,hb⟩ := tally_some ht
    exact ⟨b,hP r hr b hb⟩
  have hi : i ∈ S := by simp [hs]
  have hj : j ∈ S := by simp [hs]
  have hk : k ∈ S := by simp [hs]
  have sj : S = {j,k,i} := by ext; simp [hs]; tauto
  have sk : S = {k,i,j} := by ext; simp [hs]; tauto
  have H := six_bound 2 _ _ _ le_rfl (tally_le (P i)) (tally_le (P j)) (tally_le (P k))
    (fun ht ⟨hu,hv⟩ => opposite hs hij hik hjk hf h (all i hi ht) (some' j hj hu) (some' k hk hv))
    (fun ht ⟨hu,hv⟩ => opposite sj hjk hij.symm hik.symm hf h (all j hj ht) (some' k hk hu) (some' i hi hv))
    (fun ht ⟨hu,hv⟩ => opposite sk hik.symm hjk.symm hij hf h (all k hk ht) (some' i hi hu) (some' j hj hv))
  exact ⟨by omega,H.2⟩

end Trio

end NashFacets
