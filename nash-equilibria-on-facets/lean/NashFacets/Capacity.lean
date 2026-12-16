module

public import NashFacets.Columns
public import NashFacets.Movements
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

-- The grid and root interpolation proof generalizes five-player-nash-bounds,
-- revision 8426d59, to any allowed incidences and real or complex coefficients.
open Grid Columns Polynomial Filter
open scoped Topology
set_option linter.unusedSectionVars false

variable {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
variable {s : ι → Finset ι} {f : System ι 𝕜}

variable {k : ℕ}

private noncomputable def separatingCoord {p : Fin k → Profile ι 𝕜} (hp : Injective p)
    {a b : Fin k} (h : a ≠ b) : ι :=
  (Function.ne_iff.mp (fun h' => h (hp h'))).choose

private theorem separatingCoord_ne {p : Fin k → Profile ι 𝕜} (hp : Injective p)
    {a b : Fin k} (h : a ≠ b) :
    p a (separatingCoord hp h) ≠ p b (separatingCoord hp h) :=
  (Function.ne_iff.mp (fun h' => h (hp h'))).choose_spec

private noncomputable def separationFactor {p : Fin k → Profile ι 𝕜} (hp : Injective p)
    (a b : Fin k) (x : Profile ι 𝕜) : 𝕜 :=
  if h : a = b then 1
  else
    let i := separatingCoord hp h
    (x i-p b i)/(p a i-p b i)

private theorem separationFactor_affine {p : Fin k → Profile ι 𝕜} (hp : Injective p)
    (a b : Fin k) : Multi (separationFactor hp a b) := by
  by_cases h : a = b
  · intro x i
    simp only [separationFactor,dite_eq_left h]
    ring
  · have he : separationFactor hp a b = fun x =>
        (x (separatingCoord hp h)-p b (separatingCoord hp h)) /
          (p a (separatingCoord hp h)-p b (separatingCoord hp h)) := by
      funext x
      simp [separationFactor,h]
    rw [he]
    let j := separatingCoord hp h
    intro y i
    by_cases hji : separatingCoord hp h = i
    · simp only [hji, update_self]
      ring
    · simp only [update_of_ne hji]
      ring

private noncomputable def rootBasis {p : Fin k → Profile ι 𝕜} (hp : Injective p)
    (a : Fin k) (x : Profile ι 𝕜) : 𝕜 :=
  ∏ b : Fin k, separationFactor hp a b x

private theorem rootBasis_eval {p : Fin k → Profile ι 𝕜} (hp : Injective p) (a b : Fin k) :
    rootBasis hp a (p b) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp only [rootBasis]
    apply prod_eq_one
    intro b _
    by_cases hb : a = b
    · simp [separationFactor,hb]
    · simp [separationFactor,hb, sub_ne_zero.mpr (separatingCoord_ne hp hb)]
  · rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ b) (by simp [separationFactor,h])

private theorem rootBasis_degree {p : Fin k → Profile ι 𝕜} (hp : Injective p) (a : Fin k) :
    DegreeBound k (rootBasis hp a) := by
  unfold rootBasis
  simpa only [Finset.card_fin] using product_of_affine univ (separationFactor hp a)
    (fun b _ => of_separatelyAffine (separationFactor_affine hp a b))

private theorem interpolation_at_roots {p : Fin k → Profile ι 𝕜} (hp : Injective p)
    {d : Nat} (hd : k ≤ d) (y : Fin k → 𝕜) :
    ∃ f : Profile ι 𝕜 → 𝕜, DegreeBound d f ∧ ∀ a, f (p a) = y a := by
  refine ⟨fun x => ∑ a : Fin k, y a*rootBasis hp a x, ?_, ?_⟩
  · apply DegreeBound.sum
    intro a _ i
    exact ((rootBasis_degree hp a i).mono hd).const_mul (y a)
  · intro a
    simp [rootBasis_eval, mul_ite, Finset.sum_ite_eq']

theorem bound_of_gridMatrix {g : System ι 𝕜} {d : Nat} (hn : Fintype.card ι ≤ d+1) (hk : k ≤ d)
    (hg : Along s g) (hdet : (gridMatrix s hn g).det ≠ 0) {p : Fin k → Profile ι 𝕜} (hp : Injective p)
    (hroot : ∀ a i, g i (p a) = 0) :
    k ≤ capacity s := by
  classical
  let I := {w : Nodes ι d // exceptional s hn w}
  let M : Matrix (Fin k) I 𝕜 := fun a w => column s hn g w.val (p a)
  have hM : Surjective M.mulVec := by
    intro y
    obtain ⟨f,hf,hfy⟩ := interpolation_at_roots hp hk y
    have hG := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((gridMatrix s hn g).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
    obtain ⟨c,hc⟩ := hG (fun v => f (gridPoint v))
    let F (x : Profile ι 𝕜) := ∑ w : Nodes ι d, column s hn g w x * c w
    have hF : DegreeBound d F := by
      apply DegreeBound.sum
      intro w _ i
      simpa only [mul_comm] using (column_degree s hn hg w i).const_mul (c w)
    have hEq : F = f := grid_unique hF hf (fun v => congrFun hc v)
    refine ⟨fun w => c w.val,?_⟩
    funext a
    have hzero : (∑ w ∈ univ.filter (fun w : Nodes ι d => ¬ exceptional s hn w),
        column s hn g w (p a)*c w) = 0 := by
      apply sum_eq_zero
      intro w hw
      rw [column_vanish s hn (hroot a) (mem_filter.mp hw).2, zero_mul]
    have hsum : (∑ w : I, column s hn g w.val (p a)*c w.val) = F (p a) := by
      have hmem (w : Nodes ι d) : w ∈ univ.filter (exceptional s hn) ↔ exceptional s hn w := by
        simp
      rw [Finset.sum_subtype (univ.filter (exceptional s hn)) hmem
        (fun w => column s hn g w (p a)*c w) |>.symm]
      change _ = ∑ w : Nodes ι d, column s hn g w (p a)*c w
      have ht := sum_filter_add_sum_filter_not (univ : Finset (Nodes ι d)) (exceptional s hn)
        (fun w => column s hn g w (p a)*c w)
      rwa [hzero, add_zero] at ht
    change (∑ w : I, column s hn g w.val (p a)*c w.val) = y a
    rw [hsum,hEq,hfy]
  have hle := M.mulVecLin.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hM, finrank_top] at hle
  have hfin : k ≤ Nat.card I := by
    simpa only [Module.finrank_pi, Fintype.card_fin, Nat.card_eq_fintype_card] using hle
  exact hfin.trans (exceptional_card s hn)


theorem zeros_bound (hf : Along s f) {p : Fin k → Profile ι 𝕜}
    (hp : Injective p) (hr : ∀ a, Simple f (p a)) : k ≤ capacity s := by
  let d := max (Fintype.card ι) k
  have hn : Fintype.card ι ≤ d+1 := (le_max_left _ _).trans (Nat.le_succ _)
  have hk : k ≤ d := le_max_right _ _
  let g := line f (benchmark s)
  have hreg : ∀ a, Simple (g 0) (p a) := by simpa [g] using hr
  have he := (line_smooth hf (along_benchmark s)).persist hp hreg
  obtain ⟨U,hU,hopen,h0⟩ := eventually_nhds_iff.mp he
  have hfinite := finite_setOfPred_isRoot (detPolynomial_ne_zero s hn f)
  obtain ⟨t,htU,htpol⟩ := dense_iff_inter_open.mp (hfinite.countable.dense_compl 𝕜) U hopen ⟨0,h0⟩
  obtain ⟨q,hq,hqr⟩ := hU t htU
  have hdet : (gridMatrix s hn (g t)).det ≠ 0 := by
    intro e
    exact htpol ((eval_detPolynomial s hn f t).trans e)
  exact bound_of_gridMatrix hn hk (hf.line' (along_benchmark s) t)
    hdet hq (fun a => (hqr a).1)

def opp (i : ι) := univ.erase i

theorem derangement_capacity : capacity (@opp ι _ _) = numDerangements (Fintype.card ι) := by
  have he : Matchings (@opp ι _ _) = ↥(derangements ι) := by
    unfold Matchings opp derangements
    simp
    rfl
  unfold capacity
  rw [he, Nat.card_eq_fintype_card, card_derangements_eq_numDerangements]


theorem capacity_bound {I : Type} [Finite I] (hf : Along s f) {p : I → Profile ι 𝕜}
    (hp : Injective p) (hr : ∀ a, Simple f (p a)) : Nat.card I ≤ capacity s := by
  let e := (Finite.equivFin I).symm
  exact zeros_bound hf (hp.comp e.injective) fun a => hr (e a)

theorem simple_exhaust {I : Type} [Finite I] (hf : Along s f) {p : I → Profile ι 𝕜}
    (hp : Injective p) (hr : ∀ a, Simple f (p a)) (hc : capacity s ≤ Nat.card I)
    {x : Profile ι 𝕜} (hx : Simple f x) : ∃ a, p a = x := by
  by_contra! hn
  let q : Option I → Profile ι 𝕜 := (Option.elim · x p)
  have hqi : Injective q := by
    rintro (_|a) (_|b) h
    · rfl
    · exact absurd h.symm (hn b)
    · exact absurd h (hn a)
    · exact congrArg some (hp h)
  have hqr : ∀ a, Simple f (q a) := by rintro (_|a); exact hx; exact hr a
  have h := (capacity_bound hf hqi hqr).trans hc
  let _ := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card] at h
  omega

end NashFacets
