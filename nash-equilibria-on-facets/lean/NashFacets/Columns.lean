module

public import NashFacets.Grid
public import NashFacets.Products

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

-- Adapted from the grid columns of five-player-nash-bounds (8426d59).
-- Each row may now involve an arbitrary subset of the variables.
namespace Columns

open Grid Polynomial
set_option linter.unusedSectionVars false

variable {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

variable {d : ℕ}
def node (h : Fintype.card ι ≤ d+1) (i : ι) : Fin (d+1) := ⟨((Fintype.equivFin ι) i).val, ((Fintype.equivFin ι) i).isLt.trans_le h⟩

variable (s : ι → Finset ι)

def exceptional (h : Fintype.card ι ≤ d+1) (w : Nodes ι d) : Prop :=
  ∀ i : ι, ∃ j : {j // j ∈ s i}, w j.val = node h i

theorem exceptional_card (h : Fintype.card ι ≤ d+1) :
    Nat.card {w // exceptional s h w} ≤ capacity s := by
  classical
  let I := {w // exceptional s h w}
  let choose (w : I) (i : ι) := (w.property i).choose
  have hchoose (w : I) (i : ι) : w.val (choose w i).val = node h i :=
    (w.property i).choose_spec
  have hinj (w : I) : Injective fun i => (choose w i).val := by
    intro i j he
    change (choose w i).val = (choose w j).val at he
    have hi := (hchoose w i).symm.trans ((congrArg w.val he).trans (hchoose w j))
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    exact congrArg (fun z : Fin (d+1) => z.val) hi
  let perm (w : I) := Equiv.ofBijective (fun i => (choose w i).val)
    ⟨hinj w, Finite.surjective_of_injective (hinj w)⟩
  let f : I → Matchings s := fun w => ⟨perm w,fun i => (choose w i).property⟩
  have hf : Injective f := by
    intro u v he
    apply Subtype.ext
    funext j
    obtain ⟨i,hi⟩ := (perm u).surjective j
    have hperm : perm u = perm v := congrArg Subtype.val he
    change (choose u i).val = j at hi
    have hj : (choose v i).val = j := by
      exact (congrArg (fun p : ι ≃ ι => p i) hperm).symm.trans hi
    calc
      u.val j = u.val (choose u i).val := congrArg u.val hi.symm
      _ = node h i := hchoose u i
      _ = v.val (choose v i).val := (hchoose v i).symm
      _ = v.val j := congrArg v.val hj
  exact Nat.card_le_card_of_injective f hf

noncomputable def missed (h : Fintype.card ι ≤ d+1) {w : Nodes ι d} (hw : ¬ exceptional s h w) : ι :=
  (not_forall.mp hw).choose

private theorem missed_ne (h : Fintype.card ι ≤ d+1) {w : Nodes ι d} (hw : ¬ exceptional s h w)
    {j : ι} (hj : j ∈ s (missed s h hw)) : w j ≠ node h (missed s h hw) :=
  fun h' => (not_forall.mp hw).choose_spec ⟨⟨j,hj⟩,h'⟩

noncomputable def gridFactor {d : Nat} (w : Fin (d+1)) (omitRoots : Finset (Fin (d+1))) :
    𝕜[X] :=
  ∏ k ∈ (univ.erase w) \ omitRoots, (X - C (k.val : 𝕜))

private theorem gridFactor_base_degree {d : Nat} (w : Fin (d+1)) :
    (gridFactor (𝕜 := 𝕜) w ∅).natDegree = d := by
  rw [gridFactor, sdiff_empty, natDegree_finsetProd_X_sub_C_eq_card,
    card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
  omega

private theorem gridFactor_omit_degree {d : Nat} {w v : Fin (d+1)} (h : v ≠ w) :
    (gridFactor (𝕜 := 𝕜) w {v}).natDegree + 1 ≤ d := by
  have hv : v ∈ (univ : Finset (Fin (d+1))).erase w := mem_erase.mpr ⟨h,mem_univ _⟩
  have hc := card_pos.mpr ⟨v,hv⟩
  rw [gridFactor, natDegree_finsetProd_X_sub_C_eq_card, sdiff_singleton_eq_erase,
    card_erase_of_mem hv]
  simpa [card_erase_of_mem (mem_univ w)] using (show _ by omega : ((univ.erase w).card-1)+1 ≤ (univ.erase w).card)

private theorem gridFactor_restore {d : Nat} {w v : Fin (d+1)} (h : v ≠ w) :
    (X - C (v.val : 𝕜)) * gridFactor w {v} = gridFactor w ∅ := by
  rw [gridFactor, gridFactor, sdiff_singleton_eq_erase, sdiff_empty, mul_comm]
  exact prod_erase_mul _ _ (mem_erase.mpr ⟨h,mem_univ _⟩)

noncomputable def basisFunction (w : Nodes ι d) (x : Profile ι 𝕜) : 𝕜 :=
  ∏ j : ι, (gridFactor (w j) ∅).eval (x j)

noncomputable def multiplier (h : Fintype.card ι ≤ d+1) (w : Nodes ι d) (i : ι) (x : Profile ι 𝕜) : 𝕜 :=
  ∏ j : ι, (gridFactor (w j) (if j ∈ s i then {node h i} else ∅)).eval (x j)

noncomputable def column (h : Fintype.card ι ≤ d+1) (g : System ι 𝕜) (w : Nodes ι d) (x : Profile ι 𝕜) : 𝕜 := by
  classical
  exact if hw : exceptional s h w then basisFunction w x
    else g (missed s h hw) x * multiplier s h w (missed s h hw) x

theorem column_vanish (h : Fintype.card ι ≤ d+1) {g : System ι 𝕜} {x : Profile ι 𝕜}
    (hx : ∀ i, g i x = 0) {w : Nodes ι d} (hw : ¬ exceptional s h w) :
    column s h g w x = 0 := by simp [column,hw,hx]

theorem column_degree (h : Fintype.card ι ≤ d+1) {g : System ι 𝕜} (hg : Along s g) (w : Nodes ι d) :
    DegreeBound d (column s h g w) := by
  intro j
  by_cases hw : exceptional s h w
  · have he : column s h g w = basisFunction w := by funext x; simp [column,hw]
    rw [he]
    have ht := coordinate_product (fun j => gridFactor (𝕜 := 𝕜) (w j) ∅) j
    unfold basisFunction
    simpa only [gridFactor_base_degree] using ht
  · have he : column s h g w = fun x => g (missed s h hw) x * multiplier s h w (missed s h hw) x := by
      funext x
      simp [column,hw]
    rw [he]
    let i := missed s h hw
    let p := fun k => gridFactor (𝕜 := 𝕜) (w k) (if k ∈ s i then {node h i} else ∅)
    have hp : DegreeIn (p j).natDegree j (multiplier (𝕜 := 𝕜) s h w i) := coordinate_product p j
    by_cases hj : j ∈ s i
    · apply ((of_separatelyAffine (hg i).1 j).mul hp).mono
      have hne := (missed_ne s h hw hj).symm
      have hk := gridFactor_omit_degree (𝕜 := 𝕜) hne
      simpa only [p,ite_eq_left hj, Nat.add_comm 1] using hk
    · have hd : DegreeIn 0 j (g i) := fun x =>
        ⟨C (g i x),by simp,fun z => by simp [(hg i).2 j hj]⟩
      have hp' : DegreeIn d j (multiplier (𝕜 := 𝕜) s h w i) := by
        simpa [p, hj, gridFactor_base_degree] using hp
      simpa only [zero_add] using hd.mul hp'

private theorem benchmark_column (h : Fintype.card ι ≤ d+1) (w : Nodes ι d) :
    column s h (benchmark s : System ι 𝕜) w = basisFunction w := by
  funext x
  by_cases hw : exceptional s h w
  · simp [column,hw]
  · simp only [column, dite_eq_right hw, benchmark, factors]
    let i := missed s h hw
    have he : (∏ j ∈ s i, (x j-tag i)) =
        ∏ j : ι, if j ∈ s i then x j-tag i else 1 := by
      rw [← Finset.prod_filter]
      simp
    rw [he]
    unfold multiplier basisFunction
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    by_cases hj : j ∈ s i
    · have hr := congrArg (Polynomial.eval (x j)) (gridFactor_restore (missed_ne s h hw hj).symm)
      dsimp [i] at hj
      simp only [i,ite_eq_left hj]
      simpa only [eval_mul,eval_sub,eval_X,eval_C,tag,node] using hr
    · simp [hj, i]

private theorem gridFactor_eq_zero_at {d : Nat} {w v : Fin (d+1)} (h : v ≠ w) :
    (gridFactor w ∅).eval (v.val : 𝕜) = 0 := by
  rw [gridFactor, sdiff_empty, eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩) (by simp)

private theorem gridFactor_nonzero_at {d : Nat} (w : Fin (d+1)) :
    (gridFactor w ∅).eval (w.val : 𝕜) ≠ 0 := by
  rw [gridFactor, sdiff_empty, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  have he : (w.val : 𝕜) ≠ j.val := by
    intro h
    exact (ne_of_mem_erase hj) (Fin.ext (by exact_mod_cast h.symm))
  simpa using sub_ne_zero.mpr he

private theorem basis_grid_zero {w v : Nodes ι d} (h : v ≠ w) :
    basisFunction w (gridPoint v : Profile ι 𝕜) = 0 := by
  have he : ∃ i, v i ≠ w i := by
    by_contra! ht
    exact h (funext ht)
  obtain ⟨i,hi⟩ := he
  exact prod_eq_zero (mem_univ i) (gridFactor_eq_zero_at hi)

private theorem basis_grid_nonzero (w : Nodes ι d) :
    basisFunction w (gridPoint w : Profile ι 𝕜) ≠ 0 :=
  prod_ne_zero_iff.mpr (fun j _ => gridFactor_nonzero_at (w j))

noncomputable def gridMatrix (h : Fintype.card ι ≤ d+1) (g : System ι 𝕜) : Matrix (Nodes ι d) (Nodes ι d) 𝕜 :=
  Matrix.of fun v w => column s h g w (gridPoint v)

theorem benchmark_matrix_det (h : Fintype.card ι ≤ d+1) :
    (gridMatrix s h (benchmark s : System ι 𝕜)).det ≠ 0 := by
  classical
  have he : gridMatrix s h (benchmark s : System ι 𝕜) = Matrix.diagonal (fun w => basisFunction w (gridPoint w)) := by
    ext v w
    change column s h (benchmark s) w (gridPoint v) = _
    rw [benchmark_column]
    by_cases hv : v = w
    · subst v
      simp
    · rw [Matrix.diagonal_apply_ne _ hv, basis_grid_zero hv]
  rw [he, Matrix.det_diagonal]
  exact prod_ne_zero_iff.mpr fun w _ => basis_grid_nonzero w

private theorem column_gameLine (h : Fintype.card ι ≤ d+1) (g : System ι 𝕜) (t : 𝕜)
    (w : Nodes ι d) (x : Profile ι 𝕜) :
    column s h (line g (benchmark s) t) w x = (1-t)*column s h g w x+t*column s h (benchmark s) w x := by
  by_cases hw : exceptional s h w
  · simp only [column,dite_eq_left hw]
    ring
  · simp only [column,dite_eq_right hw]
    unfold line
    ring

noncomputable def detPolynomial (h : Fintype.card ι ≤ d+1) (g : System ι 𝕜) : 𝕜[X] :=
  Matrix.det (Matrix.of fun v w : Nodes ι d =>
    (1-X)*C (gridMatrix s h g v w) + X*C (gridMatrix s h (benchmark s : System ι 𝕜) v w))

theorem eval_detPolynomial (h : Fintype.card ι ≤ d+1) (g : System ι 𝕜) (t : 𝕜) :
    (detPolynomial s h g).eval t = (gridMatrix s h (line g (benchmark s) t)).det := by
  rw [detPolynomial, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext v w
  change ((1-X)*C (gridMatrix s h g v w)+X*C (gridMatrix s h (benchmark s : System ι 𝕜) v w)).eval t =
    column s h (line g (benchmark s) t) w (gridPoint v)
  rw [column_gameLine]
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C]
  rfl

theorem detPolynomial_ne_zero (h : Fintype.card ι ≤ d+1) (g : System ι 𝕜) : detPolynomial s h g ≠ 0 := by
  intro he
  have hdet := eval_detPolynomial s h g 1
  rw [he, eval_zero, line_one] at hdet
  exact benchmark_matrix_det s h hdet.symm

end Columns

end NashFacets
