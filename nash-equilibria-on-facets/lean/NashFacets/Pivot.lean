module

public import NashFacets.Four

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


/-- A single affine factor per opponent, with an arbitrary constant multiplier. -/
def ProductRow (i : ι) (f : Profile ι ℝ → ℝ) :=
  ∃ (b : ℝ) (a : ι → ℝ → ℝ), (∀ j ∈ opp i, affine (a j)) ∧
    ∀ x, f x = b * ∏ j ∈ opp i, a j (x j)

def Except (q : ι) (f : System ι ℝ) := ∀ i, i ≠ q → ProductRow i (f i)

variable {i j q : ι} {s : Face ι} {f : System ι ℝ} {x y : Profile ι ℝ}
variable {σ τ : Equiv.Perm ι}

structure Pivot (s : Face ι) (f : System ι ℝ) (x : Profile ι ℝ) (σ : Equiv.Perm ι) : Prop where
  reg : Regular s f x
  moves : ∀ i, σ i ∈ allowed s i
  slope_ne : ∀ i, slope (equations s f i) x (σ i) ≠ 0

theorem Regular.pivot (h : Regular s f x) (hf : Along opp f) : ∃ σ, Pivot s f x σ := by
  have hh := jac_det.mp h.1.2
  rw [← Matrix.det_transpose, Matrix.det_apply'] at hh
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hi (i : ι) : slope (equations s f i) x (σ i) ≠ 0 :=
    prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (mem_univ _)
  exact ⟨σ,h,fun i => by
    by_contra he
    exact hi i ((equations_fit s hf i).slope_zero he),hi⟩

theorem Pivot.active (h : Pivot s f x σ) (hi : s i = none) :
    f i x = 0 ∧ slope (f i) x (σ i) ≠ 0 ∧ σ i ≠ i := by
  exact ⟨by simpa [equations,hi] using h.reg.1.1 i,
    by simpa [slope,equations,hi] using h.slope_ne i,
    ((allowed_iff _).mp h.moves i).mpr ((mixer_mem _).mpr hi)⟩

theorem active_factor {g : Profile ι ℝ → ℝ} {a : ι → ℝ → ℝ} {b : ℝ}
    (hg : ∀ z, g z = b * ∏ r ∈ opp i, a r (z r))
    (hj : j ≠ i) (hx : g x = 0) (hn : slope g x j ≠ 0) :
    a j (x j) = 0 ∧ a j 1 - a j 0 ≠ 0 := by
  let A := b * ∏ k ∈ (opp i).erase j, a k (x k)
  have he (v : ℝ) : g (update x j v) = A * a j v := by
    rw [hg,← prod_erase_mul (opp i) _ (show j ∈ opp i by simp [opp,hj]),update_self]
    unfold A
    rw [mul_assoc]
    congr 2
    exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]
  rw [slope,he,he,← mul_sub] at hn
  have hz := he (x j)
  rw [update_eq_self,hx] at hz
  exact ⟨(mul_eq_zero.mp hz.symm).resolve_left (left_ne_zero_of_mul hn),right_ne_zero_of_mul hn⟩

theorem Pivot.pin (h : Pivot s f x σ) {t : Face ι} (h' : Pivot t f y τ) (hi : s i = none)
    (hi' : t i = none) (he : σ i = τ i) (hp : ProductRow i (f i)) : x (σ i) = y (σ i) := by
  obtain ⟨b,a,ha,hf⟩ := hp
  obtain ⟨hx,hn,hj⟩ := h.active hi
  obtain ⟨hy,hm,hk⟩ := h'.active hi'
  rw [← he] at hm
  obtain ⟨hx',hm'⟩ := active_factor hf hj hx hn
  have hy' := (active_factor hf hj hy hm).1
  rw [(ha _ (by simp [opp,hj])).through hx',mul_eq_zero,or_iff_right hm',sub_eq_zero] at hy'
  exact hy'.symm

theorem Pivot.equal (h : Pivot s f x σ) (h' : Pivot s f y σ) (hf : Along opp f)
    (he : Except q f) : x = y := by
  have hp (i : ι) (hi : i ≠ q) : x (σ i) = y (σ i) := by
    cases hu : s i with
    | none => exact h.pin h' hu hu rfl (he i hi)
    | some b =>
      have hs : σ i = i := by simpa [allowed,hu] using h.moves i
      rw [hs]
      exact (show x i = action b by simpa [equations,hu,sub_eq_zero] using h.reg.1.1 i).trans
        (show y i = action b by simpa [equations,hu,sub_eq_zero] using h'.reg.1.1 i).symm
  funext r
  obtain ⟨i,rfl⟩ := σ.surjective r
  by_cases hi : i = q
  · subst i
    refine (equations_fit _ hf q).singleton_eq (h.reg.1.1 q) (h'.reg.1.1 q) ?_ (h.slope_ne q)
    intro k _ hk
    obtain ⟨i,rfl⟩ := σ.surjective k
    exact hp i (σ.injective.ne_iff.mp hk)
  exact hp _ hi

end NashFacets
