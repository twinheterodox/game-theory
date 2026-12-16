module

public import NashFacets.Differences
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


def rowsIdeal (p : ι → RingP ι) := Ideal.span (Set.range p)

def force (J : Ideal (RingP ι)) (r : RingP ι) : Ideal (RingP ι) where
  carrier := {u | u * r ∈ J}
  add_mem' := fun {x y} hx hy => by
    change (x+y) * r ∈ J
    rw [add_mul]
    exact J.add_mem hx hy
  zero_mem' := by change 0 * r ∈ J; simp
  smul_mem' := fun a b hb => by
    change a * b * r ∈ J
    rw [mul_assoc]
    exact J.mul_mem_left _ hb

omit [Fintype ι] [DecidableEq ι] in
theorem forced_row (p : ι → RingP ι) (r : RingP ι) (i : ι) :
    p i ∈ force (rowsIdeal p) r :=
  (rowsIdeal p).mul_mem_right _ (Ideal.subset_span (Set.mem_range_self i))

theorem det_multiplier {p : ι → RingP ι} {A : Matrix ι ι (RingP ι)}
    {v : ι → RingP ι} (ha : A.mulVec v = p) (c : ι → RingP ι) :
    A.det ∈ force (rowsIdeal p) (∑ j, c j * v j) := by
  let J := rowsIdeal p
  change A.det * _ ∈ J
  rw [Finset.mul_sum]
  have he : A.adjugate.mulVec p = A.det • v := by
    rw [← ha,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  apply J.sum_mem
  intro j _
  rw [← mul_assoc,mul_comm _ (c j),mul_assoc]
  apply J.mul_mem_left
  change (A.det • v) j ∈ J
  rw [← he]
  exact J.sum_mem fun k _ => J.mul_mem_left _
    (show p k ∈ J from Ideal.subset_span (Set.mem_range_self _))

theorem det_nonzero {p : ι → RingP ι} (hp : InDegrees p) {x : Profile ι ℂ}
    (hx : Simple (base p) x) {A : Matrix ι ι (RingP ι)} (ha : A.mulVec (diff x) = p)
    {u : Profile ι ℂ} (hu : ∀ j, u j ≠ 0) : eval (ray u x) A.det ≠ 0 := by
  let M := (MvPolynomial.eval (ray u x)).mapMatrix A
  let y (v : Profile ι ℂ) (j : ι) := v j / u j
  have he (v : Profile ι ℂ) (i : ι) :
      M.mulVec v i = (∏ k ∈ opp i, u k) * (jac (base p) x).mulVec (y v) i := by
    rw [Matrix.mulVec,dotProduct,Matrix.mulVec,dotProduct,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hw : M i j * u j = (∏ k ∈ opp i, u k) * jac (base p) x i j :=
      entry (hp i) (hx.1 i) (c := A i) (congrFun ha i) u j
    have hu' := hu j
    unfold y
    field_simp
    linear_combination v j * hw
  rw [RingHom.map_det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro v w h
  have hv : y v = y w := by
    apply hx.2
    funext i
    apply mul_left_cancel₀ (show (∏ k ∈ opp i, u k) ≠ 0 from prod_ne_zero_iff.mpr fun k _ => hu k)
    exact (he v i).symm.trans ((congrFun h i).trans (he w i))
  exact funext fun j => (div_left_inj₀ (hu j)).mp (congrFun hv j)

theorem simple_certificate {p : ι → RingP ι} (hp : InDegrees p) {x : Profile ι ℂ}
    (hx : Simple (base p) x) {i : ι} {r : RingP ι} (hr : Form (D i) r)
    (hz : eval (front x) r = 0) {u : Profile ι ℂ} (hu : ∀ j, u j ≠ 0) :
    ∃ a ∈ force (rowsIdeal p) r, eval (ray u x) a ≠ 0 := by
  choose b hb using fun j => decompose_at (hp j) (x := x) (hx.1 j)
  let A := Matrix.of b
  have ha : A.mulVec (diff x) = p := funext hb
  obtain ⟨c,rfl⟩ := decompose_at hr hz
  exact ⟨A.det,det_multiplier ha c,det_nonzero hp hx ha hu⟩

omit [DecidableEq ι] in
theorem power_mem (J : Ideal (RingP ι)) (v : RingP ι)
    (hv : ∀ z : PairPoint ι, (∀ a ∈ J, eval z a = 0) → eval z v = 0) :
    ∃ n : ℕ, v ^ n ∈ J := by
  change v ∈ J.radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff]
  intro z hz
  rw [mem_zeroLocus_iff] at hz
  simp only [aeval_eq_eval] at hz ⊢
  exact hv z hz

end Recovery

end NashFacets
