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

-- proofs
theorem elimination (p q r s : ℝ) (a b c d : ℝ → ℝ) (x y z : ℝ)
    (ha : a x+b x*z = 0) (hc : c x+d x*y = 0) :
    elim p q r s a b c d x = b x*d x*payoff p q r s y z := by
  unfold elim payoff
  rw [eq_neg_of_add_eq_zero_left ha,eq_neg_of_add_eq_zero_left hc]
  ring

/-- The two nonzero cofactors alternatives follow from the nonzero
active Jacobian determinant by expanding along its first row. -/
theorem distinct_abscissas {p q r s : ℝ} {a b c d : ℝ → ℝ}
    {x y z w u v : ℝ} (h : root p q r s a b c d x y z)
    (k : root p q r s a b c d w u v)
    (reg : (b x ≠ 0 ∧ q+s*z ≠ 0) ∨ (d x ≠ 0 ∧ r+s*y ≠ 0))
    (ne : (x,y,z) ≠ (w,u,v)) : x ≠ w := by
  rintro rfl
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  obtain ⟨_,_,_,k₁,k₂,k₃⟩ := k
  unfold payoff at h₁ k₁
  rcases reg with ⟨hb,hq⟩ | ⟨hd,hr⟩
  · have hz : z = v := mul_left_cancel₀ hb (by linarith)
    subst v
    have hy : y = u := mul_left_cancel₀ hq (by linear_combination h₁ - k₁)
    exact ne (by rw [hy])
  · have hy : y = u := mul_left_cancel₀ hd (by linarith)
    subst u
    have hz : z = v := mul_left_cancel₀ hr (by linear_combination h₁ - k₁)
    exact ne (by rw [hz])

private theorem quad {Q : ℝ → ℝ} {l x w : ℝ}
    (e : ∀ t, Q t = mix (Q 0) (Q 1) t + t*(t-1)*l)
    (hx : x ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) (hn : x ≠ w)
    (u : Q x = 0) (v : Q w = 0) (nz : Q 0 ≠ 0) : 0 < Q 0*Q 1 := by
  have a := e x
  have b := e w
  rw [u] at a
  rw [v] at b
  unfold mix at a b
  have h₀ : Q 0 = x*w*l := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination w*a - x*b
  have h₁ : Q 1 = (1-x)*(1-w)*l := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination (w-1)*a + (1-x)*b
  have hl : l ≠ 0 := fun h => nz (by rw [h₀,h,mul_zero])
  rw [h₀,h₁,show x*w*l*((1-x)*(1-w)*l) = x*w*(1-x)*(1-w)*l^2 by ring]
  exact mul_pos (mul_pos (mul_pos (mul_pos hx.1 hw.1) (sub_pos.mpr hx.2))
    (sub_pos.mpr hw.2)) (sq_pos_of_ne_zero hl)

theorem slope_change {a b : ℝ → ℝ} (ha : affine a) (hb : affine b)
    {y z : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1)
    (h : a 0+b 0*y=0) (k : a 1+b 1*z=0) (hs : side a b) :
    b 0*b 1 < 0 := by
  obtain ⟨e,t,he,ht,hu,hv⟩ := hs
  rw [ha t,hb t] at hu
  unfold mix at hu
  have ha₀ : a 0+b 0*e = t*((a 0+b 0*e)-(a 1+b 1*e)) := by linear_combination hu
  have ha₁ : a 1+b 1*e = (t-1)*((a 0+b 0*e)-(a 1+b 1*e)) := by linear_combination hu
  have hneg : (a 0+b 0*e)*(a 1+b 1*e) < 0 := by
    generalize (a 0+b 0*e)-(a 1+b 1*e) = m at ha₀ ha₁
    have hm : m ≠ 0 := by intro h'; rw [h',mul_zero] at ha₀ ha₁; exact hv (ha₀.trans ha₁.symm)
    rw [ha₀,ha₁,show t*m*((t-1)*m) = t*(t-1)*m^2 by ring]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr ht.2)) (sq_pos_of_ne_zero hm)
  have ht' : 0 < (e-y)*(e-z) := by
    rcases he with rfl|rfl
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hy.1) (sub_neg.mpr hz.1)
    · exact mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hz.2)
  apply neg_of_mul_neg_left _ ht'.le
  rw [eq_neg_of_add_eq_zero_left h,eq_neg_of_add_eq_zero_left k] at hneg
  convert hneg using 1
  ring

/-- With two regular interior zeros and both x-facets occupied, at least
one of the other players cannot have an occupied facet. -/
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
  rintro ⟨h₁,h₂⟩
  have bs := slope_change ha hb hz hz' a₀ a₁ h₁
  have ds := slope_change hc hd hy hy' c₀ c₁ h₂
  let Q := elim p q r s a b c d
  let l := p*(b 1-b 0)*(d 1-d 0)-q*(b 1-b 0)*(c 1-c 0)-
    r*(a 1-a 0)*(d 1-d 0)+s*(a 1-a 0)*(c 1-c 0)
  have e (t : ℝ) : Q t = mix (Q 0) (Q 1) t + t*(t-1)*l := by
    unfold Q elim l
    rw [ha t,hb t,hc t,hd t]
    unfold mix
    ring
  have bad : Q 0*Q 1 < 0 := by
    unfold Q
    rw [elimination p q r s a b c d 0 y₀ z₀ a₀ c₀,
        elimination p q r s a b c d 1 y₁ z₁ a₁ c₁]
    convert mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg bs ds)
      (mul_neg_of_neg_of_pos f₀ f₁) using 1
    ring
  have nx := distinct_abscissas h k reg ne
  obtain ⟨hx,_,_,hF,hB,hD⟩ := h
  obtain ⟨hw,_,_,kF,kB,kD⟩ := k
  have zx : Q x = 0 := by unfold Q; rw [elimination _ _ _ _ _ _ _ _ _ _ _ hB hD,hF,mul_zero]
  have zw : Q w = 0 := by unfold Q; rw [elimination _ _ _ _ _ _ _ _ _ _ _ kB kD,kF,mul_zero]
  exact (quad e hx hw nx zx zw (left_ne_zero_of_mul bad.ne)).not_ge bad.le

theorem unused_factor (j k l u v : ℝ) (hne : j ≠ k)
    (hj : G j u v = 0) (hk : G k u v = 0) :
    G l u v = -(l-j)*(l-k)/100000 := by
  unfold G at *
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination (l-k)*hj + (j-l)*hk

theorem left_intersections (j k : ℝ) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hk : 1 ≤ k) (hk' : k ≤ 3) :
    ∃ u v w z : ℝ, 1/3 < u ∧ u < 1/2 ∧ 1/2 < w ∧ w < 2/3 ∧
      v ∈ Ioo (0:ℝ) 1 ∧ z ∈ Ioo (0:ℝ) 1 ∧
      G j u v = 0 ∧ G k u v = 0 ∧ G j w z = 0 ∧ G k w z = 0 := by
  let V : ℝ → ℝ := fun u => 1/4+u/2-j*k/100000
  let P := fun u => (u-1/3)*(V u-7/12)+(j+k)/1000
  have h1 : 1 ≤ j*k := by nlinarith
  have h2 : j*k ≤ 9 := by nlinarith
  have pa : 0 < P (1/3) := by unfold P V; linarith
  have pb : P (1/2) < 0 := by unfold P V; linarith
  have pc : 0 < P (2/3) := by unfold P V; linarith
  have ct : Continuous P := by unfold P V; fun_prop
  obtain ⟨u,hu,pu⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ)/3 ≤ 1/2)
    ct.continuousOn ⟨pb,pa⟩
  obtain ⟨w,hw,pw⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)/2 ≤ 2/3)
    ct.continuousOn ⟨pb,pc⟩
  have hit (t : ℝ) (ht : P t = 0) : G j t (V t) = 0 ∧ G k t (V t) = 0 := by
    unfold P V at ht
    unfold G V
    constructor
    · linear_combination -j/100 * ht
    · linear_combination -k/100 * ht
  refine ⟨u,V u,w,V w,hu.1,hu.2,hw.1,hw.2,?_,?_,(hit u pu).1,(hit u pu).2,hit w pw⟩
  · unfold V; constructor <;> linarith [hu.1,hu.2]
  · unfold V; constructor <;> linarith [hw.1,hw.2]

/-- Apply the opposite-facet obstruction in the three coordinate orders.
The left block contributes at most two full facets. -/
theorem six_bound (left x y z : ℕ) (hl : left ≤ 2) (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2)
    (cx : x = 2 → ¬ (0 < y ∧ 0 < z)) (cy : y = 2 → ¬ (0 < z ∧ 0 < x))
    (cz : z = 2 → ¬ (0 < x ∧ 0 < y)) :
    left+x+y+z ≤ 6 ∧ (x+y+z = 4 →
      (x=2 ∧ y=2 ∧ z=0) ∨ (x=2 ∧ y=0 ∧ z=2) ∨ (x=0 ∧ y=2 ∧ z=2)) := by
  omega

end NashFacets
