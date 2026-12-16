module

public import NashFacets.Products
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
variable {s : ι → Finset ι} {f : System ι 𝕜}


open Filter
open scoped Topology

variable {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P]
    [CompleteSpace P]

def SmoothFamily (g : P → System ι 𝕜) :=
  (∀ y i, Multi (g y i)) ∧ ContDiff 𝕜 1 (fun z : P × Profile ι 𝕜 => vector (g z.1) z.2)

theorem line_smooth {g : System ι 𝕜} (hf : Along s f) (hg : Along s g) :
    SmoothFamily (line f g) := by
  refine ⟨fun t i => (hf.line' hg t i).1, contDiff_pi.mpr ?_⟩
  intro i
  exact ((contDiff_const.sub contDiff_fst).mul ((hf i).1.smooth.comp contDiff_snd)).add
    (contDiff_fst.mul ((hg i).1.smooth.comp contDiff_snd))

theorem Simple.local_family {g : P → System ι 𝕜} (hg : SmoothFamily g)
    {a : P} {x : Profile ι 𝕜} (h : Simple (g a) x) :
    ∃ q : P → Profile ι 𝕜, q a = x ∧ ContinuousAt q a ∧ ∀ᶠ y in 𝓝 a, Simple (g y) (q y) := by
  let F := fun z : P × Profile ι 𝕜 => vector (g z.1) z.2
  have hF : ContDiff 𝕜 1 F := hg.2
  have he (b : P) (v : Profile ι 𝕜) :
      ⇑(stateDerivative (𝕜 := 𝕜) F (b,v)) = (jac (g b) v).mulVec := by
    rw [stateDerivative_eq F (hF.differentiable (by norm_num) _)]
    exact funext (jac_apply (hg.1 b) v)
  have hi : Injective (stateDerivative (𝕜 := 𝕜) F (a,x)) := by rw [he]; exact h.2
  obtain ⟨q,hq,hc,hr⟩ := rootBranch hF (show F (a,x) = 0 from funext h.1) hi
  refine ⟨q,hq,hc,?_⟩
  have hh := (continuous_stateDerivative F hF).continuousAt.comp
    (continuousAt_id.prodMk hc)
  have hOpen : IsOpen {L : Profile ι 𝕜 →L[𝕜] Profile ι 𝕜 | Injective L} :=
    ContinuousLinearMap.isOpen_injective
  have hreg : ∀ᶠ y in 𝓝 a, Injective (stateDerivative (𝕜 := 𝕜) F (y,q y)) :=
    hh.tendsto.eventually (hOpen.mem_nhds (by simpa [hq] using hi))
  filter_upwards [hr,hreg] with y hy hiy
  rw [he] at hiy
  exact ⟨fun i => congrFun hy i,hiy⟩

omit [Fintype ι] [DecidableEq ι] [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P]
  [CompleteSpace P] in
theorem eventually_inj {I : Type} [Finite I] {q : I → P → Profile ι 𝕜} {a : P}
    (hp : Injective fun i => q i a) (hc : ∀ i, ContinuousAt (q i) a) :
    ∀ᶠ y in 𝓝 a, Injective fun i => q i y := by
  have hboth (i j : I) : ∀ᶠ y in 𝓝 a, i ≠ j → q i y ≠ q j y := by
    by_cases he : i = j
    · exact Eventually.of_forall (fun _ hn => (hn he).elim)
    · exact ((hc i).ne_iff_eventually_ne (hc j)).mp (hp.ne he) |>.mono (fun _ h _ => h)
  have hall : ∀ᶠ y in 𝓝 a, ∀ i j, i ≠ j → q i y ≠ q j y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hboth i)
  exact hall.mono fun _ hy i j he => by_contra fun hn => hy i j hn he

theorem SmoothFamily.persist {g : P → System ι 𝕜} (hg : SmoothFamily g)
    {a : P} {I : Type} [Finite I] {p : I → Profile ι 𝕜} (hp : Injective p)
    (hr : ∀ i, Simple (g a) (p i)) :
    ∀ᶠ y in 𝓝 a, ∃ q : I → Profile ι 𝕜, Injective q ∧ ∀ i, Simple (g y) (q i) := by
  choose q hq hc hs using fun i => (hr i).local_family hg
  have hi : Injective fun i => q i a := by simpa only [hq] using hp
  filter_upwards [eventually_inj hi hc,Filter.eventually_all.mpr hs] with y hiy hy
  exact ⟨fun i => q i y,hiy,hy⟩

end NashFacets
