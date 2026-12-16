module

public import NashFacets.Ordinary

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


def others (i j : ι) := (opp i).erase j

@[simp] theorem mem_others {k : ι} : k ∈ others i j ↔ k ≠ i ∧ k ≠ j := by
  simp [others,opp,and_comm]

@[simp] theorem not_left (i j : ι) : i ∉ others i j := by simp
@[simp] theorem not_right (i j : ι) : j ∉ others i j := by simp

theorem others_comm (i j : ι) : others i j = others j i := by ext; simp [and_comm]

theorem others_card (hne : i ≠ j) : (others i j).card = Fintype.card ι - 2 := by
  rw [others,card_erase_of_mem (by simp [opp,hne.symm]),opp,card_erase_of_mem (mem_univ _),card_univ]
  omega

def dual (i j : ι) (d e : ℝ) : System ι ℝ :=
  fun r => if r = i then gate (others i j) j d else
    if r = j then gate (others i j) i e else thresholds base r

@[simp] theorem dual_first (i j : ι) (d e : ℝ) :
    dual i j d e i = gate (others i j) j d := by simp [dual]

theorem dual_last (h : i ≠ j) (d e : ℝ) :
    dual i j d e j = gate (others i j) i e := by simp [dual,h.symm]

theorem dual_normal {r : ι} (hr : r ∈ others i j) (d e : ℝ) :
    dual i j d e r = thresholds base r := by
  simp [dual,(mem_others.mp hr).1,(mem_others.mp hr).2]

theorem dual_swap (h : i ≠ j) (d e : ℝ) : dual i j d e = dual j i e d := by
  funext r
  by_cases hr : r = i
  · subst r; rw [dual_first,dual_last h.symm,others_comm]
  by_cases ht : r = j
  · subst r; rw [dual_first,dual_last h,others_comm]
  simp [dual,hr,ht]

theorem gate_fit (hne : i ≠ j) (d : ℝ) : Fits (opp i) (gate (others i j) j d) := by
  refine ⟨gate_multi (not_right _ _) d,?_⟩
  intro k hk x t
  obtain rfl : k = i := by simpa [opp] using hk
  rw [gate_outside (not_left _ _),update_of_ne hne.symm,gate]

theorem dual_along (hne : i ≠ j) (d e : ℝ) : Along opp (dual i j d e) := by
  intro r
  by_cases hr : r = i
  · subst r; rw [dual_first]; exact gate_fit hne d
  by_cases ht : r = j
  · subst r; rw [dual_swap hne,dual_first]; exact gate_fit hne.symm e
  rw [dual_normal (mem_others.mpr ⟨hr,ht⟩)]
  exact thresholds_fit _ _

omit [Fintype ι] [DecidableEq ι] in
theorem gate_vertex (S : Finset ι) (j : ι) (hd : UnitScale S d) (a : ι → Bool) :
    ∃ q : ℚ, (q : ℝ) = gate S j d (action ∘ a) := by
  let z (r : ι) : ℚ := if a r then 1 else 0
  obtain ⟨v,hv⟩ : ∃ v : ℚ, (v : ℝ) = d := by
    rcases hd with rfl | rfl
    · exact ⟨1 / (7^S.card+1),by simp [low]⟩
    · exact ⟨7^S.card+1,by simp [high]⟩
  refine ⟨(1-z j)*(∏ k ∈ S, (z k-1/10)) - v*z j*(∏ k ∈ S, (9/10-z k)),?_⟩
  simp [gate,P,R,z,action,hv,apply_ite Rat.cast]

theorem dual_vertices (h : Opposed (others i j) d e) : AtVertices (dual i j d e) := by
  intro r a
  unfold dual
  split
  · exact gate_vertex _ _ h.left a
  split
  · exact gate_vertex _ _ h.symm.left a
  · exact base_vertices r a

end Switch

end NashFacets
