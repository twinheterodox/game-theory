module

public import NashFacets.Panels

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ : Type} [DecidableEq κ] {a c : ι → κ} {d : ι → Finset ι}
    {f : System ι ℝ} {x y : Profile ι ℝ}


def fiber (c : ι → κ) (b : κ) := univ.filter fun j => c j = b

omit [DecidableEq ι] in
@[simp] theorem mem_fiber {i : ι} {b : κ} : i ∈ fiber c b ↔ c i = b := by simp [fiber]

def SeparatedRows (a c : ι → κ) (d : ι → Finset ι) := ∀ i j, j ∈ d i → c j = a i

omit [DecidableEq ι] in
theorem SeparatedRows.split (h : SeparatedRows a c d) (b : κ) :
    SplitAt (fiber a b) (fiber c b) d := by
  intro i j hj
  simp [h i j hj]

def panelLabel (a c : ι → κ) (d : ι → Finset ι) (f : System ι ℝ)
    (x : Profile ι ℝ) (b : κ) :=
  label (ranges (fiber a b) (fiber c b) d) (panel (fiber a b) (fiber c b) f)
    (mask (fiber c b) x)

def stamp (a c : ι → κ) (d : ι → Finset ι) (f : System ι ℝ)
    (x : Profile ι ℝ) (i : ι) : ι := panelLabel a c d f x (a i) i

theorem SeparatedRows.valid (h : SeparatedRows a c d) (hf : Along d f)
    (hx : Simple f x) (i : ι) : stamp a c d f x i ∈ d i := by
  simpa [stamp,panelLabel,ranges] using label_valid (panel_fits _ _ hf)
    ((h.split (a i)).project hf hx) i

theorem SeparatedRows.dest (h : SeparatedRows a c d) (hf : Along d f)
    (hx : Simple f x) (i : ι) : c (stamp a c d f x i) = a i :=
  h _ _ (h.valid hf hx i)

theorem SeparatedRows.inj (h : SeparatedRows a c d) (hf : Along d f)
    (hx : Simple f x) : Injective (stamp a c d f x) := by
  intro i j he
  have ht := (h.dest hf hx i).symm.trans ((congrArg c he).trans (h.dest hf hx j))
  unfold stamp at he
  rw [ht] at he
  exact (panelLabel _ _ _ _ _ _).injective he

theorem SeparatedRows.unique (h : SeparatedRows a c d) (hf : Along d f)
    (hx : Simple f x) {a' : ι → κ} {d' : ι → Finset ι} {g : System ι ℝ}
    (h' : SeparatedRows a' c d') (hg : Along d' g) (hy : Simple g y)
    (b : κ) (ha : ∀ i, a i = b ↔ a' i = b)
    (hs : ∀ i, a i = b → d i = d' i ∧ f i = g i ∧
      stamp a c d f x i = stamp a' c d' g y i) (j : ι) (hj : c j = b) : x j = y j := by
  have hi : fiber a b = fiber a' b := by ext i; simp [ha]
  have hr : ranges (fiber a b) (fiber c b) d = ranges (fiber a' b) (fiber c b) d' := by
    funext i
    by_cases e : a i = b
    · simp [ranges,e,(ha i).mp e,(hs _ e).1]
    · simp [ranges,(ha i).not.mp e,hi]
  have hp : panel (fiber a b) (fiber c b) f = panel (fiber a' b) (fiber c b) g := by
    funext i
    by_cases e : a i = b
    · simp [panel,e,(ha i).mp e,(hs _ e).2.1]
    · simp [panel,(ha i).not.mp e,hi]
  have he : panelLabel a c d f x b = panelLabel a' c d' g y b := by
    ext i
    by_cases e : a i = b
    · simpa [stamp,e,(ha i).mp e] using (hs _ e).2.2
    · have hu := label_valid (panel_fits _ _ hf) ((h.split b).project hf hx) i
      have hv := label_valid (panel_fits _ _ hg) ((h'.split b).project hg hy) i
      change panelLabel a c d f x b i ∈ _ at hu
      change panelLabel a' c d' g y b i ∈ _ at hv
      rw [hr] at hu
      simp [ranges,(ha i).not.mp e] at hu hv
      exact hu.trans hv.symm
  have hxx := (h.split b).project hf hx
  unfold panelLabel at he
  rw [hr,hp] at he
  rw [hp] at hxx
  have hxy := label_unique (panel_fits _ _ hg) hxx ((h'.split b).project hg hy) he
  simpa [mask,hj] using congrFun hxy j

end NashFacets
