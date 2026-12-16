module

public import NashFacets.PairBound

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

open Filter Set
open scoped Topology

variable {𝕜 : Type*} [RCLike 𝕜] {A X : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

variable [CompleteSpace A] [FiniteDimensional 𝕜 A]
  [CompleteSpace X] [FiniteDimensional 𝕜 X]

theorem branch_inverse {F : A × X → X} (hF : ContDiff 𝕜 1 F) {a : A} {x : X}
    (hreg : Function.Injective (stateDerivative (𝕜 := 𝕜) F (a,x))) :
    ∃ g : A → X, ∀ᶠ z in 𝓝 (a,x), F z = 0 → g z.1 = z.2 := by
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
  refine ⟨fun y => (hstr.localInverse G E (a,x) (y,0)).2,?_⟩
  filter_upwards [hstr.eventually_left_inverse] with z hz he
  have he' : G z = (z.1,0) := Prod.ext rfl he
  rw [he'] at hz
  exact congrArg Prod.snd hz

end NashFacets
