module

public import NashFacets.Persistence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

abbrev Profile (ι 𝕜 : Type) := ι → 𝕜

def Multi (f : Profile ι 𝕜 → 𝕜) : Prop :=
  ∀ x i, f x = (1-x i) * f (update x i 0) + x i * f (update x i 1)

def Fits (s : Finset ι) (f : Profile ι 𝕜 → 𝕜) : Prop :=
  Multi f ∧ ∀ i ∉ s, ∀ x v, f (update x i v) = f x

def slope (f : Profile ι 𝕜 → 𝕜) (x : Profile ι 𝕜) (j : ι) : 𝕜 :=
  f (update x j 1) - f (update x j 0)

abbrev System (ι 𝕜 : Type) := ι → Profile ι 𝕜 → 𝕜

def jac (f : System ι 𝕜) (x : Profile ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => slope (f i) x j

def Simple (f : System ι 𝕜) (x : Profile ι 𝕜) : Prop :=
  (∀ i, f i x = 0) ∧ Injective (jac f x).mulVec

def Along (s : ι → Finset ι) (f : System ι 𝕜) := ∀ i, Fits (s i) (f i)

abbrev Matchings (s : ι → Finset ι) := {σ : Equiv.Perm ι // ∀ i, σ i ∈ s i}

def capacity (s : ι → Finset ι) := Nat.card (Matchings s)

omit [Fintype ι] in
theorem Multi.update_eq {f : Profile ι 𝕜 → 𝕜} (hf : Multi f) (x : Profile ι 𝕜)
    (i : ι) (t : 𝕜) : f (update x i t) = f x + (t-x i)*slope f x i := by
  have h := hf (update x i t) i
  simp only [update_self, update_idem] at h
  rw [h, hf x i]
  unfold slope
  ring

theorem Multi.smooth {f : Profile ι 𝕜 → 𝕜} (hf : Multi f) : ContDiff 𝕜 1 f := by
  have h (s : Finset ι) (z : Profile ι 𝕜) :
      ContDiff 𝕜 1 (fun x : Profile ι 𝕜 => f (fun j => if j ∈ s then x j else z j)) := by
    induction s using Finset.induction_on generalizing z with
    | empty => simpa using (contDiff_const (𝕜 := 𝕜) (n := 1)
        (c := f z) (E := Profile ι 𝕜))
    | @insert a s ha ih =>
      have hu (x : Profile ι 𝕜) (t : 𝕜) :
          update (fun j => if j ∈ insert a s then x j else z j) a t =
          fun j => if j ∈ s then x j else update z a t j := by
        funext j
        by_cases hj : j = a
        · subst j; simp [ha]
        · simp [hj]
      have he (x : Profile ι 𝕜) := hf (fun j => if j ∈ insert a s then x j else z j) a
      simp only [mem_insert_self, ite_true, hu] at he
      simp_rw [he]
      exact ((contDiff_const.sub (contDiff_apply 𝕜 (fun _ : ι => 𝕜) a)).mul (ih _)).add
        ((contDiff_apply 𝕜 (fun _ : ι => 𝕜) a).mul (ih _))
  simpa using h univ 0


theorem Multi.deriv {f : Profile ι 𝕜 → 𝕜} (h : Multi f) (x v : Profile ι 𝕜) :
    fderiv 𝕜 f x v = ∑ i, slope f x i * v i := by
  have hd := (h.smooth.differentiable (by simp) x).hasFDerivAt
  let e (i : ι) : Profile ι 𝕜 := Pi.single i 1
  have he (i : ι) : fderiv 𝕜 f x (e i) = slope f x i := by
    have hu (t : 𝕜) : x + t • e i = update x i (x i + t) := by
      funext j
      by_cases hij : j = i
      · subst j; simp [e]
      · simp [e,hij]
    have ht : HasDerivAt (fun t : 𝕜 => x + t • e i) (e i) 0 := by
      simpa using (((hasDerivAt_id' (0 : 𝕜)).smul_const (e i)).const_add x)
    have hy := hd.comp_hasDerivAt_of_eq 0 ht (by simp)
    have hw : f ∘ (fun t : 𝕜 => x + t • e i) = fun t => f x + t*slope f x i := by
      funext t
      simp only [comp_apply,hu,h.update_eq,add_sub_cancel_left]
    rw [hw] at hy
    exact hy.unique (by simpa using (((hasDerivAt_id' (0 : 𝕜)).mul_const
      (slope f x i)).const_add (f x)))
  have hv : v = ∑ i, v i • e i := by
    ext j
    simp [Finset.sum_apply,e,Pi.single_apply]
  conv => lhs; rw [hv]
  simp only [map_sum,map_smul,he,smul_eq_mul,mul_comm]

def vector (f : System ι 𝕜) (x : Profile ι 𝕜) : Profile ι 𝕜 := fun i => f i x

theorem jac_apply {f : System ι 𝕜} (hf : ∀ i, Multi (f i)) (x v : Profile ι 𝕜) :
    fderiv 𝕜 (vector f) x v = (jac f x).mulVec v := by
  have hd : ∀ i, DifferentiableAt 𝕜 (f i) x :=
    fun i => (hf i).smooth.differentiable (by simp) x
  have hh : HasFDerivAt (vector f) (ContinuousLinearMap.pi (fun i => fderiv 𝕜 (f i) x)) x :=
    hasFDerivAt_pi.mpr fun i => (hd i).hasFDerivAt
  rw [hh.fderiv]
  ext i
  exact (hf i).deriv x v

end NashFacets
