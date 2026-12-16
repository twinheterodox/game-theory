module

public import NashFacets.Factors

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

namespace Factors
variable (g : Factors c)

variable {g}

theorem Assigned.derivative (ha : g.Assigned s x a) (i : ι) (hi : s i = none)
    (v : Profile ι ℝ) : diffRow (equations s g.game i) x v =
      g.rest i (a i) x * diffRow (g.selected s a i) x v := by
  unfold selected equations
  simp only [hi]
  exact g.split_diff (ha.zero i hi) v

theorem Assigned.pure (_ha : g.Assigned s x a) (i : ι) (hi : s i ≠ none) :
    equations s g.game i = g.selected s a i := by
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hi
  funext y
  simp [selected,equations,hb]

theorem Assigned.nonzero (ha : g.Assigned s x a) (hx : Regular s g.game x)
    (i : ι) (hi : s i = none) : g.rest i (a i) x ≠ 0 := by
  obtain ⟨v,hv⟩ := hx.1.row_nonzero i
  rw [ha.derivative i hi v] at hv
  exact left_ne_zero_of_mul hv

theorem Assigned.other (ha : g.Assigned s x a) (hx : Regular s g.game x)
    (i : ι) (hi : s i = none) {b : κ} (hb : b ≠ a i) : g.part i b x ≠ 0 := by
  intro he
  exact ha.nonzero hx i hi (prod_eq_zero (mem_erase.mpr ⟨hb,mem_univ _⟩) he)

theorem Assigned.simple (ha : g.Assigned s x a) (hx : Regular s g.game x) :
    Simple (g.selected s a) x := by
  apply simple_iff.mpr
  constructor
  · intro i
    by_cases hi : s i = none
    · simpa [selected,equations,hi] using ha.zero i hi
    · rw [← ha.pure i hi]
      exact hx.1.1 i
  · intro v hv
    apply (simple_iff.mp hx.1).2
    intro i
    by_cases hi : s i = none
    · rw [ha.derivative i hi,hv,mul_zero]
    · rw [ha.pure i hi,hv]

theorem Assigned.lift (ha : g.Assigned s x a)
    (hs : Simple (g.selected s a) x) (hn : ∀ i, s i = none → g.rest i (a i) x ≠ 0) :
    Simple (equations s g.game) x := by
  apply simple_iff.mpr
  constructor
  · intro i
    by_cases hi : s i = none
    · simp [equations,hi,g.eq_mul i (a i) x,ha.zero i hi]
    · rw [ha.pure i hi]
      exact hs.1 i
  · intro v hv
    apply (simple_iff.mp hs).2
    intro i
    by_cases hi : s i = none
    · have he := hv i
      rw [ha.derivative i hi] at he
      exact (mul_eq_zero.mp he).resolve_left (hn i hi)
    · rw [← ha.pure i hi,hv]

structure Ticket (g : Factors c) (s : Face ι) (x : Profile ι ℝ) (σ : Equiv.Perm ι) : Prop where
  reg : Regular s g.game x
  moves : ∀ i, σ i ∈ allowed s i
  uses : g.Assigned s x (c ∘ σ)
  code : ∀ i, stamp (c ∘ σ) c (slots c (c ∘ σ) s) (g.selected s (c ∘ σ)) x i = σ i

theorem ticket (hx : Regular s g.game x) : ∃ σ, g.Ticket s x σ := by
  obtain ⟨a,ha⟩ := g.assign hx
  have hf := g.selected_fits ha.compat
  have hs := ha.simple hx
  have h := slots_sep c a s
  let r := stamp a c (slots c a s) (g.selected s a) x
  have hi : Injective r := h.inj hf hs
  let σ := Equiv.ofBijective r ⟨hi,Finite.surjective_of_injective hi⟩
  have he : c ∘ σ = a := funext (h.dest hf hs)
  refine ⟨σ,hx,fun i => (mem_inter.mp (h.valid hf hs i)).1,?_,?_⟩
  · rw [he]; exact ha
  · rw [he]; exact fun _ => rfl

end Factors

end NashFacets
