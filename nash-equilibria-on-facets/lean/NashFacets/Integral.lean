module

public import NashFacets.Example
public import NashFacets.Root

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}

open SplitFive


abbrev DataPoint := I → ℤ

def lift (d : ℤ) (z : DataPoint) : Point := fun i => (z i : ℝ) / d

def intG (d j u v : ℤ) : ℤ :=
  67 * (900000*(4*v-d-2*u)*d - 1000*j*(3*u-d)*(12*v-7*d) - 36*j*j*d*d)

def intL (d : ℤ) (z : DataPoint) (i : I) : ℤ :=
  ![80400000*(3*z 1-d)*d, 3600000*(67*z 0-11*d)*d,
    intG d 1 (z 0) (z 1),intG d 2 (z 0) (z 1),intG d 3 (z 0) (z 1)] i

def intR (d : ℤ) (z : DataPoint) (i : I) : ℤ :=
  let X := 12*z 4 - d
  let T := 10*z 3 - 5*d
  let Y := z 2
  let A := (252*X+1260*d)*T-379*X*d+580*d*d
  let B := (64260*d-5355*X)*T+1910*X*d-31920*d*d
  let N := 9*(X+10*d)*T-18*X*d+20*d*d
  let F := 180*((d-Y)*A+Y*B)
  ![F,F+(20*Y-19*d)*N,180*(10*T-X)*d*d,18*(2*X-d)*(5*Y-3*d)*d,1800*(Y-T)*d*d] i

def denom (d : ℤ) := 434160000000 * d^5

def intF (d : ℤ) (z : DataPoint) (i : I) : ℤ := intL d z i * intR d z i

variable {d : ℤ}

theorem intL_eq (hd : 0 < d) (z : DataPoint) (i : I) :
    (intL d z i : ℝ) = 241200000 * (d:ℝ)^2 * L i (lift d z) := by
  have : (0:ℝ) < d := by exact_mod_cast hd
  fin_cases i <;> norm_num [intL,intG,L,lift,G] <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem intR_eq (hd : 0 < d) (z : DataPoint) (i : I) :
    (intR d z i : ℝ) = 1800 * (d:ℝ)^3 * R i (lift d z) := by
  have : (0:ℝ) < d := by exact_mod_cast hd
  fin_cases i <;> norm_num [intR,R,lift] <;> field_simp <;> ring

theorem denom_pos (hd : 0 < d) : 0 < (denom d : ℝ) := by
  unfold denom
  positivity

theorem intF_eq (hd : 0 < d) (z : DataPoint) (i : I) :
    (intF d z i : ℝ) = (denom d : ℝ) * specified i (lift d z) := by
  rw [intF,Int.cast_mul,intL_eq hd,intR_eq hd]
  unfold denom specified
  push_cast
  ring

end Cert

end NashFacets
