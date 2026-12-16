module

public import NashFacets.Solve

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Switch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {S : Finset ι} {x : Profile ι ℝ} {i j u v : ι} {d e : ℝ}


section
omit [Fintype ι]

theorem Completion.swap {y : Profile ι ℝ} (h : Completion S i j u v d e x y) (hu : v ∉ S) :
    Completion S j i v u e d x y := by
  refine ⟨fun k h₁ h₂ => h.stay k h₂ h₁,h.second,h.first,
    fun hv _ => absurd hv hu,h.row2,h.row1,?_⟩
  unfold rankTwo
  rw [mul_comm,mul_comm (slope (gate S i e) y u)]
  exact h.rank

theorem both_switches (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) (hs : 0 < S.card)
    (h : Opposed S d e) (hx : AllBand S x) :
    ∃ y, Completion S i j j i d e x y := by
  obtain ⟨a,ha,hea⟩ := hx.solve hj hs h.left
  obtain ⟨b,hb,heb⟩ := hx.solve hi hs h.symm.left
  let y := update (update x i b) j a
  have hy := (hx.same hi b).same hj a
  have hp : P S y = P S x := by unfold y;rw [P_skip hj,P_skip hi]
  have hr : R S y = R S x := by unfold y;rw [R_skip hj,R_skip hi]
  have hyj : y j = a := update_self ..
  have hyi : y i = b := by simp [y,hne]
  refine ⟨y,fun k h₁ h₂ => by simp [y,h₁,h₂],hyj.symm ▸ ha,hyi.symm ▸ hb,
    fun h _ => (hj h).elim,?_,?_,?_⟩
  · rwa [gate,hyj,hp,hr]
  · rwa [gate,hyi,hp,hr]
  · rw [rankTwo,gate_self hj,gate_self hi,gate_other hi hne.symm,zero_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (add_pos hy.p (mul_pos h.left.pos hy.r)).ne')
      (neg_ne_zero.mpr (add_pos hy.p (mul_pos h.symm.left.pos hy.r)).ne')

theorem mixed_switches (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) (hs : 0 < S.card)
    (hu : u ∈ S) (h : Opposed S d e) (hx : AllBand (S.erase u) x) (hjx : band (x j)) :
    ∃ y, Completion S i j u i d e x y := by
  have hui : u ≠ i := fun e => hi (e ▸ hu)
  have hju : j ≠ u := fun e => hj (e.symm ▸ hu)
  obtain ⟨a,ha,hp,hr,hz⟩ := solve_inner hu hj hs h.left hx hjx
  let z := update x u a
  obtain ⟨b,hb,heb⟩ := solve_outer hi h.symm.left.pos hp hr
  let y := update z i b
  have hyj : y j = x j := by simp [y,z,Ne.symm hne,hju]
  have hpy : P S y = P S z := P_skip hi _ _
  have hry : R S y = R S z := R_skip hi _ _
  have hz' : gate S j d y = 0 := by
    unfold y
    rw [gate_outside hi,update_of_ne (Ne.symm hne)]
    exact hz
  have hby : band (y j) := by rwa [hyj]
  have hr' : 0 < R S y := hry.symm ▸ (show 0 < R S z from hr)
  have hp' : 0 < P S y := hpy.symm ▸ (show 0 < P S z from hp)
  refine ⟨y,fun k h₁ h₂ => by simp [y,z,h₁,h₂],by simpa [y,z,hui] using ha,
    ⟨by simpa [y] using hb,h.avoid hs hby hr' hz' heb⟩,
    fun _ hv => (hi hv).elim,hz',heb,?_⟩
  have hx' : AllBand (S.erase u) y :=
    (hx.same (notMem_erase u S) a).same (fun e => hi (mem_of_mem_erase e)) b
  rw [rankTwo,gate_slope hu hj,gate_self hi,gate_other hi hne.symm,zero_mul]
  exact mul_ne_zero (add_pos (mul_pos (sub_pos.mpr hby.valid.2) hx'.p)
    (mul_pos (mul_pos h.left.pos hby.valid.1) hx'.r)).ne'
    (neg_ne_zero.mpr (add_pos hp' (mul_pos h.symm.left.pos hr')).ne')

end

end Switch

end NashFacets
