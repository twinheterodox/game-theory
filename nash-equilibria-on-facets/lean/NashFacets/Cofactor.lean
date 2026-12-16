module

public import NashFacets.Restriction

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Trio

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {i j k : ι} {x y p : Profile ι ℝ} {S : Finset ι} {f : System ι ℝ}
    {s : Face ι} {b : Bool}

omit [Fintype ι] in
theorem slope_right (h : Within S p x) (hk : k ∈ S) (hne : j ≠ k)
    {a b : ℝ → ℝ} (he : ∀ y, Within S p y → f i y = a (y j) + b (y j)*y k) :
    slope (f i) x k = b (x j) := by
  rw [slope,he _ (h.change hk _),he _ (h.change hk _)]
  simp [hne]

theorem side_of_local (hs : S = {i,j,k}) (hik : i ≠ k) (hjk : j ≠ k)
    {a b : ℝ → ℝ} (he : ∀ y, Within S p y → f i y = a (y j) + b (y j)*y k)
    (h : ∃ e, Occupied S p f k e) : side a b := by
  obtain ⟨e,x,hx⟩ := h
  obtain ⟨σ,hσ,hmem⟩ := hx.witness
  have hm := facet_perm.mp hσ.moves
  have hij' : σ i = j := by
    have h₁ := hmem i (by simp [hs])
    have h₂ := (hm i).not.mpr hik
    have h₃ := hm.ne hik
    simpa [hs,h₂,h₃] using h₁
  have hn := (hσ.active (show facet k e i = none by simp [facet,hik])).2.1
  have hj : j ∈ S := by simp [hs]
  rw [hij',slope,he _ (hx.fixed.change hj _),he _ (hx.fixed.change hj _),
    update_self,update_self,update_of_ne hjk.symm,update_of_ne hjk.symm] at hn
  refine ⟨x k,x j,?_,(hx.reg.mix hjk).1,?_,(sub_ne_zero.mp hn).symm⟩
  · rw [hx.reg.fixed]; cases e <;> simp [action]
  · rw [← he _ hx.fixed]; exact (hx.reg.mix hik).2

theorem cofactor (hs : S = {i,j,k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : Local S p inside f x) :
    (slope (f j) x k ≠ 0 ∧ slope (f i) x j ≠ 0) ∨
    (slope (f k) x j ≠ 0 ∧ slope (f i) x k ≠ 0) := by
  obtain ⟨σ,hσ,hm⟩ := h.witness
  have ha := inside_perm.mp hσ.moves
  have nz (r : ι) := (hσ.active (i := r) rfl).2.1
  have h₁ : σ i = j ∨ σ i = k := by simpa [hs,ha i] using hm i (by simp [hs])
  have h₂ : σ j = i ∨ σ j = k := by simpa [hs,ha j] using hm j (by simp [hs])
  have h₃ : σ k = i ∨ σ k = j := by simpa [hs,ha k] using hm k (by simp [hs])
  rcases h₁ with h₁|h₁
  · have hki := h₃.resolve_right fun he => hik (σ.injective (h₁.trans he.symm))
    have hjk' := h₂.resolve_left fun he => hjk (σ.injective (he.trans hki.symm))
    exact Or.inl ⟨hjk' ▸ nz j,h₁ ▸ nz i⟩
  · have hji := h₂.resolve_right fun he => hij (σ.injective (h₁.trans he.symm))
    have hkj' := h₃.resolve_left fun he => hjk (σ.injective (hji.trans he.symm))
    exact Or.inr ⟨hkj' ▸ nz k,h₁ ▸ nz i⟩

omit [Fintype ι] in
theorem local_ne (hs : S = {i,j,k}) (h : Within S p x) (h' : Within S p y) (hne : x ≠ y) :
    (x i,x j,x k) ≠ (y i,y j,y k) := by
  simp only [ne_eq,Prod.mk.injEq]
  rintro ⟨hi,hj,hk⟩
  apply hne
  funext r
  by_cases hr : r ∈ S
  · simp [hs] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  exact (h _ hr).trans (h' _ hr).symm

end Trio

end NashFacets
