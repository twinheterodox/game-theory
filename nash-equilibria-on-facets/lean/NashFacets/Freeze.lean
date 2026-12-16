module

public import NashFacets.Pivot

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


def keep (S : Finset ι) (p : Profile ι ℝ) (f : Profile ι ℝ → ℝ) (x : Profile ι ℝ) :=
  f (fun r => if r ∈ S then x r else p r)

variable {S T : Finset ι} {p x y : Profile ι ℝ} {f : Profile ι ℝ → ℝ}

omit [Fintype ι] in
theorem Multi.keep (hf : Multi f) (T : Finset ι) (p : Profile ι ℝ) :
    Fits T (NashFacets.keep T p f) := by
  have hs (j : ι) (hj : j ∉ T) (x : Profile ι ℝ) (v : ℝ) :
      NashFacets.keep T p f (update x j v) = NashFacets.keep T p f x := by
    apply congrArg f
    funext k
    by_cases h : k = j
    · simp [h,hj]
    · simp [h]
  refine ⟨?_,hs⟩
  intro x j
  by_cases hj : j ∈ T
  · let y := fun k => if k ∈ T then x k else p k
    have he (v : ℝ) : NashFacets.keep T p f (update x j v) = f (update y j v) := by
      apply congrArg f
      funext k
      by_cases h : k = j
      · simp [h,hj]
      · simp [h,y]
    rw [he,he,show x j = y j by simp [y,hj]]
    exact hf y j
  · rw [hs j hj,hs j hj];ring

theorem Fits.keep_eq (hf : Fits S f) (hp : ∀ r ∈ S, r ∉ T → p r = x r) :
    keep T p f x = f x := by
  apply hf.congr
  intro r hr
  by_cases h : r ∈ T
  · simp [h]
  · simpa [h] using hp r hr h

theorem Fits.keep_slope (hf : Fits S f) (hp : ∀ r ∈ S, r ∉ T → p r = x r)
    {j : ι} (hj : j ∈ T) : slope (keep T p f) x j = slope f x j := by
  have he (v : ℝ) : keep T p f (update x j v) = f (update x j v) := by
    refine hf.keep_eq fun r hr hn => ?_
    rw [update_of_ne (show r ≠ j from fun h => hn (h.symm ▸ hj)),hp r hr hn]
  rw [slope,slope,he,he]

theorem frozen_conflict {i k q : ι} (hik : i ≠ k) {f : System ι ℝ} (hf : Along opp f)
    {b : Bool} {w z : Profile ι ℝ}
    (hx : Regular (facet i false) f x) (hy : Regular (facet i true) f y)
    (hw : Regular (facet k b) f w) (hz : Regular inside f z)
    (hqi : q ≠ i) (hqk : q ≠ k)
    (ha : ∀ r, r ≠ i → r ≠ k → x r = y r)
    (hb : ∀ r, r ≠ i → r ≠ k → r ≠ q → x r = w r)
    (hc : ∀ r, r ≠ i → r ≠ k → x r = z r)
    (hn : slope (f q) w i ≠ 0) : False := by
  let H := keep {i,k} x (f q)
  let L := keep {k} x (f i)
  have hH : Fits {i,k} H := (hf q).1.keep _ _
  have hL : Fits {k} L := (hf i).1.keep _ _
  have l (v : Profile ι ℝ) (hh : ∀ r, r ≠ i → r ≠ k → x r = v r) : L v = f i v :=
    (hf i).keep_eq fun r hr hu => hh r (mem_erase.mp hr).1 (by simpa using hu)
  have a (v : Profile ι ℝ) (hh : ∀ r, r ≠ i → r ≠ k → x r = v r) : H v = f q v :=
    (hf q).keep_eq fun r _ hu => hh r (by simp at hu;exact hu.1) (by simp at hu;exact hu.2)
  have e : ∀ r ∈ opp q, r ∉ ({i,k} : Finset ι) → x r = w r := by
    intro r hr hu
    simp at hu
    exact hb _ hu.1 hu.2 (mem_erase.mp hr).1
  refine plane_conflict hik hH.1 hL.1 ?_ ?_ hx.fixed hy.fixed
    (hx.mix hik.symm).1 (hy.mix hik.symm).1 ?_ ?_ ?_ ?_ (hw.mix hik).1 ?_ ?_
    (hz.inner _) ?_ ?_
  · intro u v hi hk
    exact hH.congr (by simp [hi,hk])
  · intro u v hk
    exact hL.congr (by simp [hk])
  · exact (a x (by simp)).trans (hx.mix hqi).2
  · exact (a y ha).trans (hy.mix hqi).2
  · rw [l x (by simp),l y ha]
    exact mul_neg_of_neg_of_pos hx.lo hy.hi
  · rw [hw.fixed]; cases b <;> simp [action]
  · exact ((hf q).keep_eq e).trans (hw.mix hqk).2
  · exact ((hf q).keep_slope e (mem_insert_self ..)).trans_ne hn
  · exact (l z hc).trans (hz.1.1 i)
  · exact (a z hc).trans (hz.1.1 q)

end NashFacets
