module

public import NashFacets.Sharp

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


def band (t : ℝ) := 1/5 < t ∧ t < 2/5
def valid (t : ℝ) := t ∈ Set.Ioo (0:ℝ) 1
def free (t : ℝ) := valid t ∧ ¬ band t

theorem band.valid {t : ℝ} (h : band t) : valid t := ⟨by linarith [h.1],by linarith [h.2]⟩
theorem low_free : free (1/10) := by norm_num [free,band,valid]
theorem high_free : free (9/10) := by norm_num [free,band,valid]

def P (S : Finset ι) (x : Profile ι ℝ) := ∏ k ∈ S, (x k - 1/10)
def R (S : Finset ι) (x : Profile ι ℝ) := ∏ k ∈ S, (9/10 - x k)
def gate (S : Finset ι) (j : ι) (d : ℝ) (x : Profile ι ℝ) :=
  (1 - x j) * P S x - d * x j * R S x

def low (S : Finset ι) : ℝ := 1 / (7^S.card+1)
def high (S : Finset ι) : ℝ := 7^S.card+1

section
omit [Fintype ι]

theorem P_skip (hu : u ∉ S) (x : Profile ι ℝ) (t : ℝ) :
    P S (update x u t) = P S x := factors_unused S (fun _ => 1/10) hu x t

theorem R_skip (hu : u ∉ S) (x : Profile ι ℝ) (t : ℝ) :
    R S (update x u t) = R S x := by
  exact prod_congr rfl fun k hk => by
    rw [update_of_ne (show k ≠ u from fun h => hu (h ▸ hk))]

theorem P_step (hu : u ∈ S) (x : Profile ι ℝ) (t : ℝ) :
    P S (update x u t) = (t-1/10)*P (S.erase u) x := factors_used S (fun _ => 1/10) hu x t

theorem R_step (hu : u ∈ S) (x : Profile ι ℝ) (t : ℝ) :
    R S (update x u t) = (9/10-t)*R (S.erase u) x := by
  unfold R
  rw [← mul_prod_erase S _ hu,update_self]
  exact congrArg ((9/10-t)*·) (R_skip (notMem_erase u S) x t)

theorem gate_inside (hu : u ∈ S) (hj : j ∉ S) (x : Profile ι ℝ) (d t : ℝ) :
    gate S j d (update x u t) = (1-x j)*((t-1/10)*P (S.erase u) x) -
      d*x j*((9/10-t)*R (S.erase u) x) := by
  rw [gate, P_step hu,R_step hu,update_of_ne (show j ≠ u from fun h => hj (h.symm ▸ hu))]

theorem gate_outside (hu : u ∉ S) (x : Profile ι ℝ) (j : ι) (d t : ℝ) :
    gate S j d (update x u t) = (1-update x u t j)*P S x - d*update x u t j*R S x := by
  rw [gate,P_skip hu,R_skip hu]

theorem gate_multi (hj : j ∉ S) (d : ℝ) : Multi (gate S j d) := by
  intro x u
  by_cases hu : u ∈ S
  · have he := gate_inside hu hj x d (x u)
    rw [update_eq_self] at he
    rw [gate_inside hu hj,gate_inside hu hj,he]
    ring
  · rw [gate_outside hu,gate_outside hu,gate]
    by_cases h : j = u
    · rw [h,update_self,update_self]; ring
    · rw [update_of_ne h,update_of_ne h]; ring

theorem gate_slope (hu : u ∈ S) (hj : j ∉ S) (x : Profile ι ℝ) (d : ℝ) :
    slope (gate S j d) x u = (1-x j)*P (S.erase u) x + d*x j*R (S.erase u) x := by
  rw [slope,gate_inside hu hj,gate_inside hu hj]
  ring

theorem gate_self (hj : j ∉ S) (x : Profile ι ℝ) (d : ℝ) :
    slope (gate S j d) x j = -(P S x + d*R S x) := by
  rw [slope,gate_outside hj,gate_outside hj,update_self,update_self]
  ring

theorem gate_other (hu : u ∉ S) (hne : j ≠ u) (x : Profile ι ℝ) (d : ℝ) :
    slope (gate S j d) x u = 0 := by
  rw [slope,gate_outside hu,gate_outside hu,update_of_ne hne,update_of_ne hne,sub_self]

end

end Switch

end NashFacets
