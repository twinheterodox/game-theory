module

public import NashFacets.Separation

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


section
omit [Fintype ι]

theorem solve_outer (hj : j ∉ S) (hd : 0 < d) (hp : 0 < P S x) (hr : 0 < R S x) :
    ∃ t, valid t ∧ gate S j d (update x j t) = 0 := by
  have h : 0 < P S x + d * R S x := by positivity
  refine ⟨P S x / (P S x + d * R S x),⟨div_pos hp h, (div_lt_one h).mpr
    (lt_add_of_pos_right _ (mul_pos hd hr))⟩,?_⟩
  rw [gate_outside hj,update_self]
  field_simp
  ring

theorem solve_inner (hu : u ∈ S) (hj : j ∉ S) (hs : 0 < S.card)
    (hd : UnitScale S d) (hb : AllBand (S.erase u) x) (hjx : band (x j)) :
    ∃ t, free t ∧ 0 < P S (update x u t) ∧ 0 < R S (update x u t) ∧
      gate S j d (update x u t) = 0 := by
  let A := (1-x j)*P (S.erase u) x
  let B := d*x j*R (S.erase u) x
  have ha : 0 < A := mul_pos (sub_pos.mpr hjx.valid.2) hb.p
  have hb' : 0 < B := mul_pos (mul_pos hd.pos hjx.valid.1) hb.r
  let t := (A*(1/10)+B*(9/10))/(A+B)
  have h1 : 1/10 < t := by
    unfold t
    rw [lt_div_iff₀ (add_pos ha hb')]
    linarith
  have h2 : t < 9/10 := by
    unfold t
    rw [div_lt_iff₀ (add_pos ha hb')]
    linarith
  have hz : gate S j d (update x u t) = 0 := by
    rw [gate_inside hu hj]
    calc
      _ = A*(t-1/10)-B*(9/10-t) := by unfold A B; ring
      _ = 0 := by unfold t; field_simp; ring
  refine ⟨t,⟨⟨by linarith,by linarith⟩,?_⟩,?_,?_,hz⟩
  · intro ht
    refine hd.separate hs ?_ ?_ hz
    · intro k hk
      by_cases he : k = u
      · rwa [he,update_self]
      · rw [update_of_ne he]
        exact hb _ (mem_erase.mpr ⟨he,hk⟩)
    · rw [update_of_ne (show j ≠ u from fun e => hj (e.symm ▸ hu))]
      exact hjx
  · rw [P_step hu]
    exact mul_pos (sub_pos.mpr h1) hb.p
  · rw [R_step hu]
    exact mul_pos (sub_pos.mpr h2) hb.r

theorem AllBand.same (hx : AllBand S x) (hj : j ∉ S) (t : ℝ) : AllBand S (update x j t) := by
  intro k hk
  rw [update_of_ne (show k ≠ j from fun e => hj (e ▸ hk))]
  exact hx _ hk

theorem AllBand.solve (hx : AllBand S x) (hj : j ∉ S) (hs : 0 < S.card) (hd : UnitScale S d) :
    ∃ t, free t ∧ (1-t)*P S x - d*t*R S x = 0 := by
  obtain ⟨t,ht,hz⟩ := solve_outer hj hd.pos hx.p hx.r
  refine ⟨t,⟨ht,fun h => hd.separate hs (hx.same hj t) (j := j) (by rwa [update_self]) hz⟩,?_⟩
  rwa [gate_outside hj,update_self] at hz

def rankTwo (F G : Profile ι ℝ → ℝ) (x : Profile ι ℝ) (u v : ι) :=
  slope F x u * slope G x v ≠ slope F x v * slope G x u

structure Completion (S : Finset ι) (i j u v : ι) (d e : ℝ) (x y : Profile ι ℝ) : Prop where
  stay : ∀ k, k ≠ u → k ≠ v → y k = x k
  first : free (y u)
  second : free (y v)
  order : u ∈ S → v ∈ S → y u ≠ 9/10 ∧ y v = 9/10
  row1 : gate S j d y = 0
  row2 : gate S i e y = 0
  rank : rankTwo (gate S j d) (gate S i e) y u v

end

end Switch

end NashFacets
