module

public import NashFacets.Capacity

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
variable {s : ι → Finset ι} {f : System ι 𝕜}


open Polynomial Filter
open scoped Topology

theorem jac_det {x : Profile ι 𝕜} :
    Injective (jac f x).mulVec ↔ (jac f x).det ≠ 0 := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

def pivotRows (σ : Matchings s) (z : Profile ι 𝕜) : System ι 𝕜 :=
  fun i x => x (σ.val i) - z (σ.val i)

omit [Fintype ι] in
theorem pivot_fits (σ : Matchings s) (z : Profile ι 𝕜) :
    Along s (pivotRows σ z) := by
  intro i
  constructor
  · intro x j
    unfold pivotRows
    by_cases h : σ.val i = j
    · rw [h,update_self,update_self]
      ring
    · rw [update_of_ne h,update_of_ne h]
      ring
  · intro j hj x v
    exact congrArg (· - z (σ.val i)) (update_of_ne
      (show σ.val i ≠ j from fun h => hj (h ▸ σ.property i)) _ _)

theorem pivot_simple (σ : Matchings s) (z : Profile ι 𝕜) : Simple (pivotRows σ z) z := by
  have he (v : Profile ι 𝕜) (i : ι) :
      (jac (pivotRows σ z) z).mulVec v i = v (σ.val i) := by
    rw [Matrix.mulVec, dotProduct, sum_eq_single (σ.val i)]
    · simp [jac,slope,pivotRows]
    · intro j _ h
      simp [jac,slope,pivotRows,h.symm]
    · simp
  refine ⟨fun i => sub_self _,fun u v h => ?_⟩
  funext j
  obtain ⟨i,rfl⟩ := σ.val.surjective j
  exact (he u i).symm.trans ((congrFun h i).trans (he v i))

private theorem find_regular {g : System ι 𝕜} {z : Profile ι 𝕜}
    (hg : Simple g z) {P : 𝕜 → Prop} (hP : ∀ᶠ t in 𝓝 (0 : 𝕜), P t) :
    ∃ t, P t ∧ Injective (jac (line f g t) z).mulVec := by
  let Q : 𝕜[X] := Matrix.det (Matrix.of fun i j =>
    (1-X) * C (jac f z i j) + X * C (jac g z i j))
  have he (t : 𝕜) : Q.eval t = (jac (line f g t) z).det := by
    unfold Q
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [jac,slope,line]
    ring
  have hQ : Q ≠ 0 := by
    intro h
    have h1 := he 1
    rw [h,eval_zero,line_one] at h1
    exact jac_det.mp hg.2 h1.symm
  obtain ⟨U,hU,hopen,h0⟩ := eventually_nhds_iff.mp hP
  obtain ⟨t,ht,hn⟩ := dense_iff_inter_open.mp
    ((finite_setOfPred_isRoot hQ).countable.dense_compl 𝕜) U hopen ⟨0,h0⟩
  exact ⟨t,hU t ht,jac_det.mpr (fun h => hn ((he t).trans h))⟩

theorem exhaust {I : Type} [Finite I] [Nonempty I] (hf : Along s f)
    {p : I → Profile ι 𝕜} (hp : Injective p) (hr : ∀ i, Simple f (p i))
    (hcard : capacity s = Nat.card I) {z : Profile ι 𝕜} (hz : ∀ i, f i z = 0) :
    ∃ i, p i = z := by
  by_contra! hn
  have hpos : 0 < capacity s := hcard.symm ▸ Nat.card_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp hpos).1
  let g := pivotRows σ z
  let F := line f g
  have hsm := line_smooth hf (pivot_fits σ z)
  have hreg : ∀ i, Simple (F 0) (p i) := by simpa [F] using hr
  choose q hq hc hs using fun i => (hreg i).local_family hsm
  have hi : Injective fun i => q i 0 := by simpa only [hq] using hp
  have ha (i : I) : ∀ᶠ t in 𝓝 (0 : 𝕜), q i t ≠ z :=
    ((hc i).ne_iff_eventually_ne continuousAt_const).mp (by simpa [hq] using hn i)
  obtain ⟨t,⟨⟨ht,hq'⟩,hu⟩,hv⟩ := find_regular (f := f) (pivot_simple σ z)
    (((eventually_inj hi hc).and (eventually_all.mpr hs)).and (eventually_all.mpr ha))
  have hsimp : Simple (F t) z := ⟨fun i => by simp [F,g,line,hz,pivotRows],hv⟩
  obtain ⟨i,he⟩ := simple_exhaust (hf.line' (pivot_fits σ z) t) ht hq' hcard.le hsimp
  exact hu i he

end NashFacets
