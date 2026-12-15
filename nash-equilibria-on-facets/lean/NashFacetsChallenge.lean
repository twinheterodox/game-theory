module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace NashFacets
open Set

def mix (a b x : ℝ) := (1-x)*a + x*b
def affine (a : ℝ → ℝ) := ∀ x, a x = mix (a 0) (a 1) x
def payoff (p q r s y z : ℝ) := p + q*y + r*z + s*y*z

def elim (p q r s : ℝ) (a b c d : ℝ → ℝ) (x : ℝ) :=
  p*b x*d x - q*b x*c x - r*a x*d x + s*a x*c x

def root (p q r s : ℝ) (a b c d : ℝ → ℝ) (x y z : ℝ) :=
  x ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo (0:ℝ) 1 ∧ z ∈ Ioo (0:ℝ) 1 ∧
  payoff p q r s y z = 0 ∧ a x + b x*z = 0 ∧ c x+d x*y = 0

/-- Necessary conditions for occupation of a facet fixing the variable in a+bz.
The other active equation must have a simple root at an interior x. -/
def side (a b : ℝ → ℝ) :=
  ∃ e t : ℝ, (e = 0 ∨ e = 1) ∧ t ∈ Ioo (0:ℝ) 1 ∧ a t + b t*e = 0 ∧
    a 0 + b 0*e ≠ a 1 + b 1*e

def G (j u v : ℝ) := v - 1/4 - u/2 - j/100*(u-1/3)*(v-7/12) - j^2/100000

theorem elimination (p q r s : ℝ) (a b c d : ℝ → ℝ) (x y z : ℝ)
    (ha : a x+b x*z = 0) (hc : c x+d x*y = 0) :
    elim p q r s a b c d x = b x*d x*payoff p q r s y z := by
  sorry

theorem distinct_abscissas {p q r s : ℝ} {a b c d : ℝ → ℝ}
    {x y z w u v : ℝ} (h : root p q r s a b c d x y z)
    (k : root p q r s a b c d w u v)
    (reg : (b x ≠ 0 ∧ q+s*z ≠ 0) ∨ (d x ≠ 0 ∧ r+s*y ≠ 0))
    (ne : (x,y,z) ≠ (w,u,v)) : x ≠ w := by
  sorry

theorem slope_change {a b : ℝ → ℝ} (ha : affine a) (hb : affine b)
    {y z : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1)
    (h : a 0+b 0*y=0) (k : a 1+b 1*z=0) (hs : side a b) :
    b 0*b 1 < 0 := by
  sorry

theorem cube {p q r s : ℝ} {a b c d : ℝ → ℝ}
    (ha : affine a) (hb : affine b) (hc : affine c) (hd : affine d)
    {x y z w u v : ℝ} (h : root p q r s a b c d x y z)
    (k : root p q r s a b c d w u v)
    (reg : (b x ≠ 0 ∧ q+s*z ≠ 0) ∨ (d x ≠ 0 ∧ r+s*y ≠ 0))
    (ne : (x,y,z) ≠ (w,u,v)) {y₀ z₀ y₁ z₁ : ℝ}
    (hy : y₀ ∈ Ioo (0:ℝ) 1) (hy' : y₁ ∈ Ioo (0:ℝ) 1)
    (hz : z₀ ∈ Ioo (0:ℝ) 1) (hz' : z₁ ∈ Ioo (0:ℝ) 1)
    (a₀ : a 0+b 0*z₀=0) (a₁ : a 1+b 1*z₁=0)
    (c₀ : c 0+d 0*y₀=0) (c₁ : c 1+d 1*y₁=0)
    (f₀ : payoff p q r s y₀ z₀ < 0) (f₁ : 0 < payoff p q r s y₁ z₁) :
    ¬ (side a b ∧ side c d) := by
  sorry

theorem unused_factor (j k l u v : ℝ) (hne : j ≠ k)
    (hj : G j u v = 0) (hk : G k u v = 0) :
    G l u v = -(l-j)*(l-k)/100000 := by
  sorry

theorem left_intersections (j k : ℝ) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hk : 1 ≤ k) (hk' : k ≤ 3) :
    ∃ u v w z : ℝ, 1/3 < u ∧ u < 1/2 ∧ 1/2 < w ∧ w < 2/3 ∧
      v ∈ Ioo (0:ℝ) 1 ∧ z ∈ Ioo (0:ℝ) 1 ∧
      G j u v = 0 ∧ G k u v = 0 ∧ G j w z = 0 ∧ G k w z = 0 := by
  sorry

theorem six_bound (left x y z : ℕ) (hl : left ≤ 2) (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2)
    (cx : x = 2 → ¬ (0 < y ∧ 0 < z)) (cy : y = 2 → ¬ (0 < z ∧ 0 < x))
    (cz : z = 2 → ¬ (0 < x ∧ 0 < y)) :
    left+x+y+z ≤ 6 ∧ (x+y+z = 4 →
      (x=2 ∧ y=2 ∧ z=0) ∨ (x=2 ∧ y=0 ∧ z=2) ∨ (x=0 ∧ y=2 ∧ z=2)) := by
  sorry

end NashFacets
