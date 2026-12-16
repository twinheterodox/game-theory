module

public import NashFacets.BoundaryGame

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


theorem dual_facet (hne : i ≠ j) (h : Opposed (others i j) d e) (b : Bool) :
    Full (facet j b) (dual i j d e) := by
  let M := Matchings (allowed (facet j b))
  have hf (σ : M) : FacetPerm j σ.val := facet_perm.mp σ.property
  choose p hp hj hb hz hn ht using fun σ : M => facet_solution hne h (hf σ) b
  refine full_iff_enumerate.mpr ⟨p,?_,fun σ => ⟨simple_iff.mpr ⟨?_,?_⟩,?_⟩⟩
  · intro σ τ he
    have hh := hp σ
    rw [he] at hh
    rcases hh.classify (hp τ) hne with hst|⟨h₁,_⟩
    · exact Subtype.ext hst
    · exact ((hf σ).ne hne (h₁.trans (hf τ).fix)).elim
  · intro r
    by_cases hr : r = j
    · simp [hr,equations,facet,hj]
    have he : equations (facet j b) (dual i j d e) r = dual i j d e r := by
      funext y; simp [facet,equations,hr]
    rw [he]
    by_cases he' : r = i
    · rw [he',dual_first];exact hz _
    have hmem := mem_others.mpr ⟨he',hr⟩
    rw [dual_normal hmem]
    exact (hp σ).zero hmem ((hf σ r).not.mpr hr)
  · intro w hw
    have hwj : w j = 0 := by
      have h0 := hw j
      unfold equations at h0
      simpa [facet,diffRow_pin] using h0
    have hm (r : ι) (hr : r ≠ j) : diffRow (dual i j d e r) (p σ) w = 0 := by
      have h0 := hw r
      unfold equations at h0
      simpa [facet,hr] using h0
    have hr (r : ι) (ha : r ∈ others i j) : diffRow (thresholds base r) (p σ) w = 0 := by
      rw [← dual_normal ha d e]
      exact hm r (mem_others.mp ha).2
    have hw' (k : ι) (hk : k ≠ σ.val i) : w k = 0 := by
      by_cases h' : k = j
      · rwa [h']
      exact (hp σ).kill (fun r ha => (hf σ r).not.mpr (mem_others.mp ha).2) hr
        k hk (by rwa [(hf σ).fix])
    have h0 := hm i hne
    rw [dual_first,diff_one _ _ _ hw'] at h0
    have hwi := (mul_eq_zero.mp h0).resolve_left (hn σ)
    funext k
    by_cases he : k = σ.val i
    · rw [he];exact hwi
    exact hw' k he
  · intro r
    by_cases hr : r = j
    · rw [hr,dual_last hne]
      simpa [facet] using ht σ
    · simpa [test,facet,hr,valid,Set.mem_Ioo] using hb σ r hr

def Four (i j : ι) (f : System ι ℝ) :=
  Full inside f ∧ (∀ b, Full (facet i b) f) ∧ (∀ b, Full (facet j b) f)

open Filter
open scoped Topology

theorem four_maxima (hne : i ≠ j) (hm : 4 ≤ Fintype.card ι) :
    ∃ u : Game ι, RationalGame u ∧ Four i j (rows u) ∧
      (∀ r, r ≠ i → r ≠ j → rows u r = thresholds base r) ∧
      ∀ᶠ g in 𝓝 u, Four i j (rows g) := by
  let S := others i j
  have hs : 0 < S.card := by unfold S; rw [others_card hne]; omega
  have h : Opposed S (high S) (low S) := Or.inr ⟨rfl,rfl⟩
  let u := tabulate (dual i j (high S) (low S))
  have he : rows u = dual i j (high S) (low S) := tabulate_rows (dual_along hne _ _)
  have h4 : Four i j (rows u) := by
    rw [he]
    refine ⟨dual_interior hne hs h,?_,dual_facet hne h⟩
    rw [dual_swap hne]
    exact dual_facet hne.symm (by rw [others_comm j i]; exact h.symm)
  refine ⟨u,(dual_vertices h).rational,h4,?_,?_⟩
  · intro r hi hj
    rw [he,dual_normal (mem_others.mpr ⟨hi,hj⟩)]
  · filter_upwards [persist_all u] with g hg
    exact ⟨hg _ h4.1,fun b => hg _ (h4.2.1 b),fun b => hg _ (h4.2.2 b)⟩

end Switch

end NashFacets
