module

public import NashFacets.RealRows

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function


open Recovery
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def FullyMixed (f : System ι ℝ) (x : Profile ι ℝ) :=
  Simple f x ∧ ∀ i, 0 < x i ∧ x i < 1

theorem derangements_pos (n : ℕ) (hn : 2 ≤ n) : 0 < numDerangements n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [numDerangements_add_two]
    exact Nat.mul_pos (by omega) (Nat.add_pos_right _ (ih (by omega)))

theorem Simple.nonzero_row {f : System ι ℝ} {x : Profile ι ℝ} (h : Simple f x)
    (i : ι) : ∃ y, f i y ≠ 0 := by
  by_contra! he
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp h.2)
  obtain ⟨v,hv⟩ := hs (fun _ => 1)
  have hi := congrFun hv i
  simp [Matrix.mulVec,dotProduct,jac,slope,he] at hi

/-- Recovery from a maximal list, for any multiaffine opponent payoff
functions. The multiplier is unique because each regular row is nonzero. -/
theorem payoff_recovery {I : Type} [Fintype I] (hm : 4 ≤ Fintype.card ι)
    {f : System ι ℝ} (hf : Along opp f) {x : I → Profile ι ℝ}
    (hc : Fintype.card I = numDerangements (Fintype.card ι)) (hx : Injective x)
    (hr : ∀ a, FullyMixed f (x a)) (i : ι) (g : Profile ι ℝ → ℝ) (hg : Fits (opp i) g)
    (hz : ∀ a, g (x a) = 0) : ∃! c : ℝ, ∀ y, g y = c * f i y := by
  have hne : Nonempty I := Fintype.card_pos_iff.mp (hc.symm ▸ derangements_pos _ (by omega))
  obtain ⟨p,hp,hf'⟩ := represent hf
  have h : Maximal p (embed ∘ x) := by
    refine ⟨hp,?_,?_,fun a => hf'.simple (hr a).1,?_⟩
    · intro a b he
      exact hx (funext fun j => Complex.ofReal_injective (congrFun he j))
    · exact fun a j => Complex.ofReal_ne_zero.mpr (hr a |>.2 j).1.ne'
    · rw [derangement_capacity,Nat.card_eq_fintype_card,hc]
  obtain ⟨r,hg',he⟩ := to_form _ hg
  rw [weight_opp] at hg'
  have hv (a : I) : MvPolynomial.eval (front ((embed ∘ x) a)) r = 0 := by
    rw [comp_apply,he,hz,Complex.ofReal_zero]
  obtain ⟨c, hcg⟩ := recover_complex hm h hg' hv
  have hreal (y : Profile ι ℝ) : g y = c.re * f i y := by
    have ht := hcg (embed y)
    rw [he,hf'] at ht
    simpa using congrArg Complex.re ht
  refine ⟨c.re,hreal,fun d hd => ?_⟩
  obtain ⟨a⟩ := hne
  obtain ⟨y,hy⟩ := (hr a).1.nonzero_row i
  exact mul_right_cancel₀ hy ((hd y).symm.trans (hreal y))

theorem same_rows {I : Type} [Fintype I] (hm : 4 ≤ Fintype.card ι)
    {f g : System ι ℝ} (hf : Along opp f) (hg : Along opp g) {x : I → Profile ι ℝ}
    (hc : Fintype.card I = numDerangements (Fintype.card ι)) (hx : Injective x)
    (hr : ∀ a, FullyMixed f (x a)) (hs : ∀ a, FullyMixed g (x a)) :
    ∀ i, ∃ c : ℝ, c ≠ 0 ∧ ∀ y, g i y = c * f i y := by
  intro i
  obtain ⟨c,hc',_⟩ := payoff_recovery hm hf hc hx hr i (g i) (hg i)
    (fun a => (hs a).1.1 i)
  refine ⟨c,?_,hc'⟩
  have hne : Nonempty I := Fintype.card_pos_iff.mp (hc.symm ▸ derangements_pos _ (by omega))
  obtain ⟨a⟩ := hne
  obtain ⟨y,hy⟩ := (hs a).1.nonzero_row i
  intro he
  apply hy
  rw [hc',he,zero_mul]

end NashFacets
