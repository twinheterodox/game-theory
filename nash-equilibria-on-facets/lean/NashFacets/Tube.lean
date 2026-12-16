module

public import NashFacets.Limits

@[expose] public section
noncomputable section
namespace NashFacets
open Function

open Filter Set
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Face ι} {f : System ι ℝ} {x y : Profile ι ℝ} {u : Game ι}


omit [Fintype ι] [DecidableEq ι] in
theorem local_tube {Q : Game ι → Profile ι ℝ → Prop}
    (h : ∀ x ∈ Icc (0:Profile ι ℝ) 1, ∀ᶠ z : Game ι × Profile ι ℝ in 𝓝 (u,x), Q z.1 z.2) :
    ∀ᶠ v in 𝓝 u, ∀ x ∈ Icc (0:Profile ι ℝ) 1, Q v x := by
  let S := {z : Game ι × Profile ι ℝ | Q z.1 z.2}
  have hs : {u} ×ˢ Icc (0:Profile ι ℝ) 1 ⊆ interior S := by
    rintro ⟨v,x⟩ ⟨hv,hx⟩
    obtain rfl : v = u := hv
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨V,W,hV,_,hu,hw,he⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hs
  filter_upwards [hV.mem_nhds (hu (mem_singleton u))] with v hv x hx
  exact interior_subset (he (show (v,x) ∈ V ×ˢ W from ⟨hv,hw hx⟩))

theorem stable_on (h : AllRegular (rows u)) (s : Face ι) :
    ∀ᶠ v in 𝓝 u, (∀ x, Nash s (rows v) x → Regular s (rows v) x) ∧
      count s (rows v) = count s (rows u) := by
  let R := {x // Regular s (rows u) x}
  have : Finite R := regular_finite (rows_fit u) s
  choose q hq hc hr using fun a : R => a.property.persist
  have hi : Injective (fun a => q a u) := by
    intro a b he
    exact Subtype.ext ((hq a).symm.trans (he.trans (hq b)))
  have he : ∀ᶠ v in 𝓝 u, ∀ x ∈ Icc (0:Profile ι ℝ) 1, Nash s (rows v) x → ∃ a, q a v = x := by
    apply local_tube
    intro x hx
    by_cases hn : ∃ᶠ z : Game ι × Profile ι ℝ in 𝓝 (u,x), Nash s (rows z.1) z.2
    · let a : R := ⟨x,h s x ((at_limit hn).upgrade hx h)⟩
      filter_upwards [isolate a.property (hq a) (hc a) (hr a)] with z hz hz'
      exact ⟨a,hz hz'⟩
    · filter_upwards [not_frequently.mp hn] with z hz hz'
      exact (hz hz').elim
  filter_upwards [he,eventually_inj hi hc,eventually_all.mpr hr] with v hv hv' hv''
  have cover (x) (hy : Nash s (rows v) x) := hv x hy.box hy
  constructor
  · intro x hx
    obtain ⟨a,rfl⟩ := cover x hx
    exact hv'' a
  · let p : R → {x // Regular s (rows v) x} := fun a => ⟨q a v,hv'' a⟩
    have hb : Bijective p := by
      refine ⟨fun _ _ e => hv' (congrArg Subtype.val e),?_⟩
      rintro ⟨x,hx⟩
      obtain ⟨a,rfl⟩ := cover x hx.nash
      exact ⟨a,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective p hb)).symm

theorem stable_table (h : AllRegular (rows u)) :
    ∀ᶠ v in 𝓝 u, AllRegular (rows v) ∧ ∀ s, count s (rows v) = count s (rows u) := by
  filter_upwards [eventually_all.mpr (stable_on h)] with v hv
  exact ⟨fun s => (hv s).1,fun s => (hv s).2⟩

end NashFacets
