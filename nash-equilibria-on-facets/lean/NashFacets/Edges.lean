module

public import NashFacets.Crossing

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {i j k : ι} {b : Bool} {f : System ι ℝ} {x : Profile ι ℝ} {σ : Equiv.Perm ι}

def FacetPerm (i : ι) (σ : Equiv.Perm ι) := ∀ j, σ j = j ↔ j = i

def FreePerm (σ : Equiv.Perm ι) := ∀ i, σ i ≠ i

omit [DecidableEq ι] [Fintype ι] in
theorem FacetPerm.fix (h : FacetPerm i σ) : σ i = i := (h i).mpr rfl

omit [DecidableEq ι] [Fintype ι] in
theorem FacetPerm.ne (h : FacetPerm i σ) (hj : j ≠ i) : σ j ≠ i :=
  fun e => hj (σ.injective (e.trans h.fix.symm))

theorem facet_perm : (∀ j, σ j ∈ allowed (facet i b) j) ↔ FacetPerm i σ := by
  rw [allowed_iff]
  simp [opp,FacetPerm,not_iff_not]

theorem inside_perm : (∀ j, σ j ∈ allowed inside j) ↔ FreePerm σ := by
  rw [allowed_iff]
  simp [FreePerm]

theorem Regular.fixed (h : Regular (facet i b) f x) : x i = action b := by
  simpa [equations,facet,sub_eq_zero] using h.1.1 i

theorem Regular.mix (h : Regular (facet i b) f x) (hj : j ≠ i) :
    x j ∈ Set.Ioo (0:ℝ) 1 ∧ f j x = 0 := by
  constructor
  · simpa [facet,hj,test,Set.mem_Ioo] using h.2 j
  · simpa [facet,hj,equations] using h.1.1 j

theorem Regular.lo (h : Regular (facet i false) f x) : f i x < 0 := by
  simpa [test,facet] using h.2 i

theorem Regular.hi (h : Regular (facet i true) f x) : 0 < f i x := by
  simpa [test,facet] using h.2 i

theorem Regular.inner (h : Regular inside f x) (i : ι) : x i ∈ Set.Ioo (0:ℝ) 1 :=
  h.2 i

theorem Simple.column (h : Simple f x) (i : ι) : ∃ j, slope (f j) x i ≠ 0 := by
  by_contra! he
  have hv := (simple_iff.mp h).2 (Pi.single i 1) (fun j => by
    simp [diffRow,Pi.single_apply,he])
  simpa using congrFun hv i

theorem Simple.forced (h : Simple f x) {d : ι → Finset ι} (hf : Along d f)
    (hij : ∀ r, i ∈ d r → r = j) : slope (f j) x i ≠ 0 := by
  obtain ⟨r,hr⟩ := h.column i
  have hri : i ∈ d r := by
    by_contra hn
    exact hr ((hf r).slope_zero hn)
  rwa [← hij r hri]

theorem Fits.singleton_eq {g : Profile ι ℝ → ℝ} {s : Finset ι} {y : Profile ι ℝ}
    (hg : Fits s g) (hx : g x = 0) (hy : g y = 0)
    (hi : ∀ j ∈ s, j ≠ i → x j = y j) (hn : slope g x i ≠ 0) :
    x i = y i := by
  have hu : g (update x i (y i)) = g y := by
    refine hg.congr fun j hj => ?_
    by_cases h : j = i
    · rw [h,update_self]
    · rw [update_of_ne h,hi _ hj h]
  rw [hg.1.update_eq,hx,hy,zero_add,mul_eq_zero,or_iff_left hn,sub_eq_zero] at hu
  exact hu.symm

end NashFacets
