module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

/-! Adapted to real and complex scalars from the proof in
`twinheterodox/game-theory`, `five-player-nash-bounds`, revision 8426d59.

Persistence of nonsingular roots in a finite-dimensional family.
Apply the inverse function theorem to the map that keeps the parameter
and replaces the state by the value of the equations. -/

namespace NashFacets

open Filter Set
open scoped Topology

variable {𝕜 : Type*} [RCLike 𝕜] {A X : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

noncomputable def stateDerivative (F : A × X → X) (z : A × X) : X →L[𝕜] X :=
  (fderiv 𝕜 F z).comp (ContinuousLinearMap.inr 𝕜 A X)

theorem stateDerivative_eq (F : A × X → X) {a : A} {x : X}
    (hd : DifferentiableAt 𝕜 F (a,x)) :
    stateDerivative (𝕜 := 𝕜) F (a,x) = fderiv 𝕜 (fun y => F (a,y)) x := by
  have hc : HasFDerivAt (fun y : X => (a,y)) (ContinuousLinearMap.inr 𝕜 A X) x := by
    have hinr : ContinuousLinearMap.inr 𝕜 A X =
        (0 : X →L[𝕜] A).prod (ContinuousLinearMap.id 𝕜 X) := by
      ext y <;> simp
    rw [hinr]
    exact (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  exact (hd.hasFDerivAt.comp x hc).fderiv.symm

theorem continuous_stateDerivative (F : A × X → X) (hF : ContDiff 𝕜 1 F) :
    Continuous (stateDerivative (𝕜 := 𝕜) F) := by
  exact Continuous.clm_comp (hF.continuous_fderiv (by norm_num)) continuous_const

variable [CompleteSpace A] [FiniteDimensional 𝕜 A]
  [CompleteSpace X] [FiniteDimensional 𝕜 X]

theorem rootBranch {F : A × X → X} (hF : ContDiff 𝕜 1 F) {a : A} {x : X}
    (hzero : F (a,x) = 0)
    (hreg : Function.Injective (stateDerivative (𝕜 := 𝕜) F (a,x))) :
    ∃ g : A → X, g a = x ∧ ContinuousAt g a ∧ ∀ᶠ y in 𝓝 a, F (y,g y) = 0 := by
  let L := fderiv 𝕜 F (a,x)
  let G : A × X → A × X := fun z => (z.1,F z)
  let D := (ContinuousLinearMap.fst 𝕜 A X).prod L
  have hD : HasFDerivAt G D (a,x) :=
    (ContinuousLinearMap.fst 𝕜 A X).hasFDerivAt.prodMk
      (hF.differentiable (by norm_num) (a,x)).hasFDerivAt
  have hi : Function.Injective D := by
    intro u v huv
    have hfst := congrArg Prod.fst huv
    change u.1 = v.1 at hfst
    have hsnd : L u = L v := congrArg Prod.snd huv
    have hz : L (0,u.2 - v.2) = 0 := by
      have he : ((0 : A),u.2 - v.2) = u-v := by ext <;> simp [hfst]
      rw [he, map_sub, hsnd, sub_self]
    have hz' : stateDerivative (𝕜 := 𝕜) F (a,x) (u.2-v.2) = 0 := hz
    have hx : u.2 - v.2 = 0 := hreg (hz'.trans (map_zero _).symm)
    exact Prod.ext hfst (sub_eq_zero.mp hx)
  have hs : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi
  let E : (A × X) ≃L[𝕜] (A × X) :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have he : (E : (A × X) →L[𝕜] (A × X)) = D := by ext z <;> rfl
  have hG : ContDiff 𝕜 1 G := (ContinuousLinearMap.fst 𝕜 A X).contDiff.prodMk hF
  have hstr : HasStrictFDerivAt G (E : (A × X) →L[𝕜] (A × X)) (a,x) := by
    rw [he]
    exact hG.contDiffAt.hasStrictFDerivAt hD (by norm_num)
  let J : A × X → A × X := hstr.localInverse G E (a,x)
  let g : A → X := fun y => (J (y,0)).2
  have hGax : G (a,x) = (a,0) := by simp [G, hzero]
  have hJa : J (a,0) = (a,x) := by
    rw [← hGax]
    exact hstr.localInverse_apply_image
  have hc : ContinuousAt J (a,0) := hGax ▸ hstr.localInverse_continuousAt
  have hconst : ContinuousAt (fun y : A => (y,(0 : X))) a :=
    continuousAt_id.prodMk continuousAt_const
  have hg : ContinuousAt (fun y : A => J (y, (0 : X))) a :=
    ContinuousAt.comp_of_eq (f := fun y : A => (y, (0 : X))) hc hconst rfl
  refine ⟨g, congrArg Prod.snd hJa, hg.snd, ?_⟩
  have hJ : ∀ᶠ z in 𝓝 (a,0), G (J z) = z := hGax ▸ hstr.eventually_right_inverse
  filter_upwards [hconst.tendsto.eventually hJ] with y hy
  have hy₁ : (J (y,0)).1 = y := congrArg Prod.fst hy
  have hy₂ : F (J (y,0)) = 0 := congrArg Prod.snd hy
  change F (y,(J (y,0)).2) = 0
  have heq : (y,(J (y,0)).2) = J (y,0) := Prod.ext hy₁.symm rfl
  rwa [heq]


end NashFacets
