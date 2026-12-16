module

public import NashFacets.OpenGames

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {f : System ι ℝ} {d : ι → Finset ι} {x y : Profile ι ℝ}

theorem Fits.congr {g : Profile ι ℝ → ℝ} {S : Finset ι} (h : Fits S g)
    (he : ∀ i ∈ S, x i = y i) : g x = g y := by
  classical
  -- Replace the finitely many arguments outside S where the profiles differ.
  have H (U : Finset ι) (z : Profile ι ℝ)
      (hu : ∀ i ∈ U, i ∉ S) (hz : ∀ i ∉ U, z i = y i) : g z = g y := by
    induction U using Finset.induction_on generalizing z with
    | empty => exact congrArg g (funext fun i => hz i (notMem_empty i))
    | @insert a U ha ih =>
      rw [← h.2 a (hu a (mem_insert_self ..)) z (y a)]
      refine ih _ (fun i hi => hu i (mem_insert_of_mem hi)) ?_
      intro i hi
      by_cases e : i = a
      · simp [e]
      · rw [update_of_ne e,hz i (by simp [e,hi])]
  let U := univ.filter (fun j => j ∉ S)
  exact H U x (fun _ hi => (mem_filter.mp hi).2) (fun i hi => he i (by simpa [U] using hi))

theorem Fits.slope_congr {g : Profile ι ℝ → ℝ} {S : Finset ι} (h : Fits S g)
    (he : ∀ i ∈ S, x i = y i) (j : ι) : slope g x j = slope g y j := by
  have hu (t : ℝ) : g (update x j t) = g (update y j t) := by
    refine h.congr fun i hi => ?_
    by_cases e : i = j
    · simp [e]
    · rw [update_of_ne e,update_of_ne e,he _ hi]
  rw [slope,slope,hu,hu]

omit [Fintype ι] in
theorem Fits.slope_zero {g : Profile ι ℝ → ℝ} {S : Finset ι} (h : Fits S g)
    {j : ι} (hj : j ∉ S) : slope g x j = 0 := by
  rw [slope,h.2 j hj,h.2 j hj,sub_self]

abbrev SimpleSet (f : System ι ℝ) := {x // Simple f x}

theorem simple_finite (hf : Along d f) : Finite (SimpleSet f) := by
  by_contra h
  have : Infinite (SimpleSet f) := ⟨h⟩
  let p : Fin (capacity d + 1) → SimpleSet f := fun i => Infinite.natEmbedding _ i
  have hp : Injective p := (Infinite.natEmbedding _).injective.comp Fin.val_injective
  exact Nat.not_succ_le_self _ (zeros_bound hf (Subtype.val_injective.comp hp)
    (fun i => (p i).property))

def rootLabel (hf : Along d f) : SimpleSet f ↪ Matchings d := by
  have := simple_finite hf
  have h := capacity_bound hf (Subtype.val_injective (p := Simple f)) fun i => i.property
  exact ((Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb h)).trans
    (Finite.equivFin _).symm.toEmbedding

theorem Simple.exists_matching (h : Simple f x) (hf : Along d f) :
    Nonempty (Matchings d) := ⟨rootLabel hf ⟨x,h⟩⟩

def diffRow (g : Profile ι ℝ → ℝ) (x v : Profile ι ℝ) := ∑ j, slope g x j * v j

theorem diffRow_eq {v : Profile ι ℝ} (i : ι) : (jac f x).mulVec v i = diffRow (f i) x v := rfl

theorem simple_iff : Simple f x ↔ (∀ i, f i x = 0) ∧
    ∀ v : Profile ι ℝ, (∀ i, diffRow (f i) x v = 0) → v = 0 := by
  apply and_congr_right
  intro _
  constructor
  · intro h v hv
    exact h (by rw [Matrix.mulVec_zero];exact funext hv)
  · intro h v w he
    apply sub_eq_zero.mp
    apply h
    have hw : (jac f x).mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
    exact fun i => congrFun hw i

theorem Fits.diffRow_congr {g : Profile ι ℝ → ℝ} {S : Finset ι} (h : Fits S g)
    (he : ∀ i ∈ S, x i = y i) {v w : Profile ι ℝ} (hv : ∀ i ∈ S, v i = w i) :
    diffRow g x v = diffRow g y w := by
  refine sum_congr rfl fun j _ => ?_
  rw [h.slope_congr he]
  by_cases hj : j ∈ S
  · rw [hv _ hj]
  · rw [h.slope_zero hj,zero_mul,zero_mul]

theorem diffRow_pin (i : ι) (a : ℝ) (x v : Profile ι ℝ) :
    diffRow (fun z => z i - a) x v = v i := by
  unfold diffRow
  rw [sum_eq_single i]
  · simp [slope]
  · intro j _ hj
    simp [slope,Ne.symm hj]
  · simp

theorem Simple.row_nonzero (h : Simple f x) (i : ι) : ∃ v, diffRow (f i) x v ≠ 0 := by
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp h.2) (fun _ => 1)
  exact ⟨v, (show diffRow (f i) x v = 1 from congrFun hv i).trans_ne one_ne_zero⟩

end NashFacets
