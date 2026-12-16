module

public import NashFacets.Paired
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


def flip (T : ι → Bool) (x : Profile ι ℂ) : Profile ι ℂ :=
  fun j => if T j then (x j)⁻¹ else x j

def factor (T : ι → Bool) (x : Profile ι ℂ) : Profile ι ℂ :=
  fun j => if T j then x j else 1

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem flip_flip (T : ι → Bool) (x : Profile ι ℂ) : flip T (flip T x) = x := by
  funext j
  cases h : T j <;> simp [flip,h]

omit [Fintype ι] [DecidableEq ι] in
theorem flip_ne (T : ι → Bool) {x : Profile ι ℂ} (hx : ∀ j, x j ≠ 0) (j : ι) :
    flip T x j ≠ 0 := by cases h : T j <;> simp [flip,h,hx]

omit [Fintype ι] [DecidableEq ι] in
theorem factor_ne (T : ι → Bool) {x : Profile ι ℂ} (hx : ∀ j, x j ≠ 0) (j : ι) :
    factor T x j ≠ 0 := by cases h : T j <;> simp [factor,h,hx]

theorem chart_change {i : ι} {p : RingP ι} (hp : Form (D i) p) (T : ι → Bool)
    {x : Profile ι ℂ} (hx : ∀ j, x j ≠ 0) :
    chart T p x = (∏ j ∈ opp i, factor T x j) * chart (fun _ => false) p (flip T x) := by
  unfold chart
  rw [← scale hp]
  congr 2
  funext ⟨j,b⟩
  cases b <;> cases h : T j <;> simp [point,flip,factor,h,hx]

def colScale (T : ι → Bool) (x : Profile ι ℂ) (j : ι) : ℂ :=
  if T j then -((x j)⁻¹)^2 else 1

omit [Fintype ι] [DecidableEq ι] in
theorem col_ne (T : ι → Bool) {x : Profile ι ℂ} (hx : ∀ j, x j ≠ 0) (j : ι) :
    colScale T x j ≠ 0 := by cases h : T j <;> simp [colScale,h,hx]

theorem chart_slope {i : ι} {p : RingP ι} (hp : Form (D i) p) (T : ι → Bool)
    {x : Profile ι ℂ} (hx : ∀ j, x j ≠ 0) (hz : chart (fun _ => false) p (flip T x) = 0)
    (j : ι) : slope (chart T p) x j = (∏ k ∈ opp i, factor T x k) *
      (slope (chart (fun _ => false) p) (flip T x) j * colScale T x j) := by
  by_cases hji : j ∈ opp i
  · let y := update x j (2*x j)
    have hy (k) : y k ≠ 0 := by
      by_cases hk : k = j
      · subst k; simp [y,hx]
      · simp [y,hk,hx]
    have hs : flip T y = update (flip T x) j (flip T y j) := by
      funext k
      by_cases hk : k = j
      · subst k; simp
      · simp [flip,y,hk]
    have eq := chart_change hp T hy
    rw [hs, (chart_fits hp (fun _ => false)).1.update_eq, hz, zero_add] at eq
    unfold y at eq
    rw [(chart_fits hp T).1.update_eq, chart_change hp T hx, hz, mul_zero,zero_add] at eq
    have hprod : ∏ k ∈ (opp i).erase j, factor T y k =
        ∏ k ∈ (opp i).erase j, factor T x k := by
      exact prod_congr rfl fun k hk => by simp [factor,y,ne_of_mem_erase hk]
    rw [← mul_prod_erase _ _ hji, hprod] at eq
    rw [← mul_prod_erase _ _ hji]
    apply mul_left_cancel₀ (hx j)
    rw [show 2*x j-x j = x j by ring] at eq
    rw [eq]
    cases hj : T j <;>
      simp only [colScale, factor, flip, update_self,hj,Bool.false_eq_true,ite_false,ite_true]
    · ring
    · have h := hx j
      field_simp
      ring
  · simp only [slope,(chart_fits hp _).2 j hji,sub_self,zero_mul,mul_zero]


abbrev base (p : ι → RingP ι) := system (fun _ => false) p

theorem chart_simple {p : ι → RingP ι} (hp : InDegrees p) (T : ι → Bool)
    {x : Profile ι ℂ} (hx : ∀ j, x j ≠ 0) (hz : Simple (base p) (flip T x)) :
    Simple (system T p) x := by
  let u (i : ι) := ∏ k ∈ opp i, factor T x k
  let v (z : Profile ι ℂ) := fun j => colScale T x j * z j
  have hr (z : Profile ι ℂ) (i : ι) :
      (jac (system T p) x).mulVec z i = u i * (jac (base p) (flip T x)).mulVec (v z) i := by
    simp only [Matrix.mulVec, dotProduct, jac, Matrix.of_apply, base, system,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [chart_slope (hp i) T hx (hz.1 i)]
    simp only [u,v,mul_assoc]
  constructor
  · intro i
    exact (chart_change (hp i) T hx).trans (by rw [show chart _ _ _ = _ from hz.1 i, mul_zero])
  · intro a b h
    have hv : v a = v b := by
      apply hz.2
      funext i
      apply mul_left_cancel₀ (show u i ≠ 0 from prod_ne_zero_iff.mpr fun k _ => factor_ne T hx k)
      rw [← hr,← hr,h]
    exact funext fun j => mul_left_cancel₀ (col_ne T hx j) (congrFun hv j)

theorem projective_exhaust {p : ι → RingP ι} (hp : InDegrees p)
    {I : Type} [Finite I] [Nonempty I] {x : I → Profile ι ℂ}
    (hx : Injective x) (hn : ∀ a j, x a j ≠ 0) (hr : ∀ a, Simple (base p) (x a))
    (hc : capacity (@opp ι _ _) = Nat.card I) {y : PairPoint ι}
    (he : ∀ i, eval y (p i) = 0) (hy : ∀ i, ∃ b : Bool, y (i,b) ≠ 0) :
    ∃ a, ∀ i, y (i,true) = y (i,false) * x a i := by
  choose T ht using hy
  let z (i : ι) := y (i,!T i)/y (i,T i)
  have hzy : y = fun b => y (b.1,T b.1) * point T z b := by
    funext ⟨i,b⟩
    specialize ht i
    cases b <;> cases e : T i <;> simp [point,z,e] at ht ⊢ <;> field_simp
  have hz (i) : system T p i z = 0 := by
    apply (mul_eq_zero.mp _).resolve_left
      (show (∏ k ∈ opp i, y (k,T k)) ≠ 0 from prod_ne_zero_iff.mpr fun k _ => ht k)
    exact (scale (hp i) (point T z) (fun j => y (j,T j))).symm.trans
      (by rw [← hzy]; exact he i)
  have hinj : Injective (flip T ∘ x) :=
    (show LeftInverse (flip T) (flip T) from flip_flip T).injective.comp hx
  have hreg (a) : Simple (system T p) ((flip T ∘ x) a) :=
    chart_simple hp T (flip_ne T (hn a)) (by simpa using hr a)
  obtain ⟨a,ha⟩ := exhaust (hp.fits T) hinj hreg hc hz
  refine ⟨a, fun i => ?_⟩
  have hw := congrFun ha i
  specialize ht i
  have hxi := hn a i
  cases e : T i <;> simp [comp_apply,flip,z,e] at hw ht <;> field_simp at hw
  · linear_combination -hw
  · linear_combination hw

end Recovery

end NashFacets
