module

public import NashFacets.Cofactor

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Trio

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {i j k : ι} {x y p : Profile ι ℝ} {S : Finset ι} {f : System ι ℝ}
    {s : Face ι} {b : Bool}

theorem opposite (hs : S = {i,j,k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hf : Along opp f) (h : Both S p f)
    (hi : ∀ b, Occupied S p f i b) (hj : ∃ b, Occupied S p f j b)
    (hk : ∃ b, Occupied S p f k b) : False := by
  obtain ⟨x,y,hx,hy,hne⟩ := h
  obtain ⟨z,hz⟩ := hi false
  obtain ⟨w,hw⟩ := hi true
  obtain ⟨l,m,n,d,hl⟩ := bilinear_array hf p i hjk
  have eq (v : Profile ι ℝ) (hv : Within S p v) : f i v = payoff l m n d (v j) (v k) :=
    (eval_array hf hv hs hjk).trans (hl _ _)
  have sj : S = {j,i,k} := by rw [hs,insert_comm]
  have sk : S = {k,i,j} := by ext; simp [hs]; tauto
  obtain ⟨a,b,ha,hb,he⟩ := affine_form hf p sj hik
  obtain ⟨u,v,hu,hv,ht⟩ := affine_form hf p sk hij
  have rt (r : Profile ι ℝ) (hr : Local S p inside f r) :
      root l m n d a b u v (r i) (r j) (r k) :=
    ⟨hr.reg.inner i,hr.reg.inner j,hr.reg.inner k,
      (eq _ hr.fixed).symm.trans (hr.reg.1.1 i),
      (he _ hr.fixed).symm.trans (hr.reg.1.1 j),
      (ht _ hr.fixed).symm.trans (hr.reg.1.1 k)⟩
  have reg := cofactor hs hij hik hjk hx
  have hsel : j ∈ S := by simp [hs]
  have ksel : k ∈ S := by simp [hs]
  have hj' : slope (f i) x j = m + d*x k := by
    rw [slope,eq _ (hx.fixed.change hsel _),eq _ (hx.fixed.change hsel _)]
    simp [payoff,hjk.symm]
    ring
  have hk' : slope (f i) x k = n + d*x j := by
    rw [slope,eq _ (hx.fixed.change ksel _),eq _ (hx.fixed.change ksel _)]
    simp [payoff,hjk]
    ring
  rw [hj',hk',slope_right hx.fixed ksel hik he,slope_right hx.fixed hsel hij ht] at reg
  have hz' : z i = 0 := hz.reg.fixed
  have hw' : w i = 1 := hw.reg.fixed
  refine cube ha hb hu hv (rt x hx) (rt y hy) reg (local_ne hs hx.fixed hy.fixed hne)
    (hz.reg.mix hij.symm).1 (hw.reg.mix hij.symm).1 (hz.reg.mix hik.symm).1
    (hw.reg.mix hik.symm).1 ?_ ?_ ?_ ?_ ?_ ?_
    ⟨side_of_local sj hjk hik he hk,side_of_local sk hjk.symm hij ht hj⟩
  · simpa only [hz'] using (he z hz.fixed).symm.trans (hz.reg.mix hij.symm).2
  · simpa only [hw'] using (he w hw.fixed).symm.trans (hw.reg.mix hij.symm).2
  · simpa only [hz'] using (ht z hz.fixed).symm.trans (hz.reg.mix hik.symm).2
  · simpa only [hw'] using (ht w hw.fixed).symm.trans (hw.reg.mix hik.symm).2
  · rw [← eq _ hz.fixed]; exact hz.reg.lo
  · rw [← eq _ hw.fixed]; exact hw.reg.hi

end Trio

end NashFacets
