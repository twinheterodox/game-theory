module

public import NashFacets.Labels

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


def Carries (I J : Finset ι) (σ : Equiv.Perm ι) := ∀ i, σ i ∈ J ↔ i ∈ I

open Classical in
def frame (I J : Finset ι) : Equiv.Perm ι :=
  if h : ∃ σ : Equiv.Perm ι, Carries I J σ then h.choose else 1

def mask (J : Finset ι) (x : Profile ι ℝ) : Profile ι ℝ :=
  fun j => if j ∈ J then x j else 0

def panel (I J : Finset ι) (f : System ι ℝ) : System ι ℝ :=
  fun i => if i ∈ I then f i else fun x => x (frame I J i)

def ranges (I J : Finset ι) (d : ι → Finset ι) (i : ι) : Finset ι :=
  if i ∈ I then d i else {frame I J i}

def SplitAt (I J : Finset ι) (d : ι → Finset ι) := ∀ i j, j ∈ d i → (j ∈ J ↔ i ∈ I)

variable {I J : Finset ι} {d : ι → Finset ι} {f : System ι ℝ} {x : Profile ι ℝ}

theorem SplitAt.frame_ok (hs : SplitAt I J d) (hm : Nonempty (Matchings d)) :
    Carries I J (frame I J) := by
  classical
  obtain ⟨σ,h⟩ := hm.some
  have he : ∃ σ : Equiv.Perm ι, Carries I J σ := ⟨σ,fun i => hs _ _ (h i)⟩
  rw [frame,dite_eq_left he]
  exact he.choose_spec

theorem panel_fits (I J : Finset ι) (hf : Along d f) :
    Along (ranges I J d) (panel I J f) := by
  intro i
  by_cases hi : i ∈ I
  · simpa [panel,ranges,hi] using hf i
  · have ht : panel I J f i = factors {frame I J i} 0 := by
      funext x
      simp [factors,panel,hi]
    rw [ht]
    simpa [ranges,hi] using (factors_fits {frame I J i} (0 : Profile ι ℝ))

theorem diffRow_coord (i : ι) (x v : Profile ι ℝ) :
    diffRow (fun z => z i) x v = v i := by
  simpa using diffRow_pin i 0 x v

theorem SplitAt.project (hs : SplitAt I J d) (hf : Along d f) (hx : Simple f x) :
    Simple (panel I J f) (mask J x) := by
  have hF := hs.frame_ok (hx.exists_matching hf)
  have he (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ d i) : mask J x j = x j := by
    simp [mask,(hs i j hj).mpr hi]
  apply simple_iff.mpr
  constructor
  · intro i
    by_cases hi : i ∈ I
    · simp only [panel,hi,ite_true, (hf i).congr (he i hi)]
      exact hx.1 i
    · simp [panel,hi,mask,(hF i).not.mpr hi]
  · intro v hv
    have ho (j : ι) (hj : j ∉ J) : v j = 0 := by
      obtain ⟨i,rfl⟩ := (frame I J).surjective j
      simpa [panel,(hF i).not.mp hj,diffRow_coord] using hv i
    apply (simple_iff.mp hx).2
    intro i
    by_cases hi : i ∈ I
    · rw [← (hf i).diffRow_congr (he i hi) (w := v) (v := v) (by simp)]
      simpa [panel,hi] using hv i
    · apply sum_eq_zero
      intro j _
      by_cases hj : j ∈ d i
      · rw [ho _ ((hs i j hj).not.mpr hi),mul_zero]
      · rw [(hf i).slope_zero hj,zero_mul]

open Classical in
def label (d : ι → Finset ι) (f : System ι ℝ) (x : Profile ι ℝ) : Equiv.Perm ι :=
  if h : Along d f ∧ Simple f x then (rootLabel h.1 ⟨x,h.2⟩).val else 1

theorem label_valid (hf : Along d f) (hx : Simple f x) (i : ι) :
    label d f x i ∈ d i := by
  rw [label,dite_eq_left (And.intro hf hx)]
  exact (rootLabel hf ⟨x,hx⟩).property i

theorem label_unique (hf : Along d f) {y : Profile ι ℝ}
    (hx : Simple f x) (hy : Simple f y) (he : label d f x = label d f y) : x = y := by
  rw [label,dite_eq_left (And.intro hf hx),label,dite_eq_left (And.intro hf hy)] at he
  exact congrArg Subtype.val ((rootLabel hf).injective (Subtype.ext he))

end NashFacets
