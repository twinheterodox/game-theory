module

public import NashFacets.Six

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace SplitFive


def L (i : I) (p : I → ℝ) : ℝ :=
  ![p 1 - 1/3, p 0 - 11/67, G 1 (p 0) (p 1), G 2 (p 0) (p 1), G 3 (p 0) (p 1)] i

def R (i : I) (p : I → ℝ) : ℝ :=
  let X := (12*p 4 - 1)/10
  let T := 10*p 3 - 5
  let Y := p 2
  let A := (252*X+126)*T-379*X+58
  let B := (6426-5355*X)*T+1910*X-3192
  let N := (X+1)*T-2*X+2/9
  let F := (1-Y)*A + Y*B
  ![F,F+(Y-19/20)*N,T-X,(X-1/20)*(Y-3/5),Y-T] i

def specified (i : I) (p : I → ℝ) := L i p * R i p

theorem L_fits (i : I) : Fits ((fiber block false).erase i) (L i) := by
  constructor
  · intro p j
    fin_cases i <;> fin_cases j <;> norm_num [L,G,Function.update_apply] <;> ring
  · intro j h p v
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact h (by decide))

set_option maxHeartbeats 2000000 in
theorem R_fits (i : I) : Fits ((fiber block true).erase i) (R i) := by
  constructor
  · intro p j
    fin_cases i <;> fin_cases j <;> norm_num [R,Function.update_apply] <;> ring
  · intro j h p v
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact h (by decide))

def exampleFactors : Factors block where
  part i b := if b then R i else L i
  respects i b := by cases b; exact L_fits i; exact R_fits i

theorem factored : exampleFactors.game = specified := by
  funext i p
  simp [exampleFactors,Factors.game,specified,mul_comm]

theorem fit : Along opp specified := factored ▸ exampleFactors.along

end SplitFive

end NashFacets
