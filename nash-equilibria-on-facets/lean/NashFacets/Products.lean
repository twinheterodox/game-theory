module

public import NashFacets.Rows

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
variable {s : ι → Finset ι} {f : System ι 𝕜}

def factors (S : Finset ι) (c : ι → 𝕜) (x : Profile ι 𝕜) := ∏ j ∈ S, (x j - c j)

omit [Fintype ι] in
theorem factors_unused (S : Finset ι) (c : ι → 𝕜) {j : ι} (hj : j ∉ S)
    (x : Profile ι 𝕜) (t : 𝕜) : factors S c (update x j t) = factors S c x := by
  exact prod_congr rfl fun k hk => by rw [update_of_ne (show k ≠ j from
    fun h => hj (h ▸ hk))]

omit [Fintype ι] in
theorem factors_used (S : Finset ι) (c : ι → 𝕜) {j : ι} (hj : j ∈ S)
    (x : Profile ι 𝕜) (t : 𝕜) :
    factors S c (update x j t) = (t - c j) * factors (S.erase j) c x := by
  unfold factors
  rw [← mul_prod_erase S _ hj, update_self]
  congr 1
  exact factors_unused (S.erase j) c (notMem_erase j S) x t

omit [Fintype ι] in
theorem factors_fits (S : Finset ι) (c : ι → 𝕜) : Fits S (factors S c) := by
  refine ⟨?_,fun j hj => factors_unused S c hj⟩
  intro x j
  by_cases hj : j ∈ S
  · rw [factors_used S c hj, factors_used S c hj]
    have he := factors_used S c hj x (x j)
    rw [update_eq_self] at he
    rw [he]
    ring
  · rw [factors_unused S c hj, factors_unused S c hj]
    ring

def tag (i : ι) : 𝕜 := ((Fintype.equivFin ι) i).val

def benchmark (s : ι → Finset ι) : System ι 𝕜 := fun i => factors (s i) (fun _ => tag i)

theorem along_benchmark (s : ι → Finset ι) : Along s (benchmark s : System ι 𝕜) :=
  fun _ => factors_fits _ _

def line (f g : System ι 𝕜) (t : 𝕜) : System ι 𝕜 := fun i x => (1-t)*f i x+t*g i x

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem line_zero (f g : System ι 𝕜) : line f g 0 = f := by
  funext i x
  simp [line]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem line_one (f g : System ι 𝕜) : line f g 1 = g := by
  funext i x
  simp [line]

omit [Fintype ι] in
theorem Along.line' {g : System ι 𝕜} (hf : Along s f) (hg : Along s g) (t : 𝕜) :
    Along s (line f g t) := by
  intro i
  constructor
  · intro x j
    unfold line
    conv => lhs; rw [(hf i).1 x j, (hg i).1 x j]
    ring
  · intro j hj x v
    simp only [line,(hf i).2 j hj,(hg i).2 j hj]

end NashFacets
