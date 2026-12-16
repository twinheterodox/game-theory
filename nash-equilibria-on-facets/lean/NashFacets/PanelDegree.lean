module

public import NashFacets.Slice

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Cube

def degree (n : ℕ) (d : ι → ℤ) (s : Finset ι) : ι → ℤ :=
  fun j => (n : ℤ) + (if j ∈ s then n else 0 : ℤ) + d j

def Graded (n : ℕ) (d : ι → ℤ) (z : Panels ι) := ∀ s v, Form (degree n d s) (z s v)

def Closed (n k : ℕ) (z : Panels ι) :=
  ∀ s : Finset ι, s.card = k+1 → ∀ v, delta (pureAxes ι n) z s v = 0

def Flat (z : Panels ι) := ∀ s v i, i ∈ s → ∀ b, z s (update v i b) = z s v

def Exact (n k : ℕ) (z : Panels ι) :=
  ∃ y : Panels ι, ∀ s : Finset ι, s.card = k → ∀ v, delta (pureAxes ι n) y s v = z s v

variable {n k : ℕ} {i : ι} {s : Finset ι} {z : Panels ι} {d : ι → ℤ}

omit [Fintype ι] in
theorem degree_insert (n) (d : ι → ℤ) (hi : i ∉ s) (b : Bool) :
    degree n d (insert i s) = n • wt (i,b) + degree n d s := by
  ext j
  by_cases h : j = i
  · subst j
    simp [degree,wt,hi]
    ring
  · simp [degree,wt,h]

omit [Fintype ι] in
theorem degree_erase (n) (d : ι → ℤ) (hi : i ∈ s) (b : Bool) :
    degree n d s = n • wt (i,b) + degree n d (s.erase i) := by
  simpa only [insert_erase hi] using degree_insert n d (notMem_erase i s) b

theorem form_signed {p : RingP ι} (hp : Form d p) (s : Finset ι) (i : ι) :
    Form d (sgn s i * p) := by
  unfold sgn
  generalize (_ : Finset ι).card = r
  rcases neg_one_pow_eq_or (RingP ι) r with h|h
  · rwa [h,one_mul]
  · rw [h,neg_one_mul]
    exact hp.neg

theorem Graded.delta' (hz : Graded n d z) :
    Graded n d (delta (pureAxes ι n) z) := by
  intro t v
  refine IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  rw [smul_eq_mul]
  apply form_signed
  apply IsWeightedHomogeneous.sub
  · rw [smul_eq_mul,degree_erase n d hj false]
    exact ((isWeightedHomogeneous_X ℂ wt (j,false)).pow n).mul (hz _ _)
  · rw [smul_eq_mul,degree_erase n d hj true]
    exact ((isWeightedHomogeneous_X ℂ wt (j,true)).pow n).mul (hz _ _)

theorem Graded.shrink' (hz : Graded n d z) (j : ι) : Graded n d (shrink n j z) := by
  intro t v
  rw [shrink]
  split
  · exact isWeightedHomogeneous_zero _ _ _
  · rename_i hj
    apply form_signed
    have hu (b) := degree_insert n d hj b
    have h := hz (insert j t) v
    cases e : v j
    · rw [takePart,ite_eq_right (by decide),AddMonoidHom.neg_apply]
      rw [hu true] at h
      exact (peel_form h).neg
    · rw [takePart,ite_eq_left rfl]
      rw [hu false] at h
      exact peel_form h

theorem Graded.bound (hz : Graded n d z) (s : Finset ι) (v : Mask ι) (i : ι)
    {m : ExpP ι} (hm : (z s v).coeff m ≠ 0) :
    (m (i,true) : ℤ) + m (i,false) = degree n d s i := by
  have ht := hz s v hm
  exact (wt_pair m i).symm.trans (congrFun ht i)

theorem Graded.low (hz : Graded n d z) (hi : d i < 0) (hs : i ∉ s) (v) : Low n i (z s v) := by
  intro m hm
  have hb := hz.bound s v i hm
  simp [degree,hs] at hb
  omega

theorem exact_minus_one (hz : Graded n d z) (hc : Closed n k z) (hf : Flat z) (hi : d i = -1) :
    Exact n k z := by
  refine ⟨shrink n i z,fun s hs v => ?_⟩
  by_cases h : i ∈ s
  · refine on_axis z s h v (hf s v i h) ?_
    intro m hm
    have hb := hz.bound s v i hm
    simp [degree,h,hi] at hb
    omega
  · exact off_axis z s h v (hc _ (by rw [card_insert_of_notMem h,hs]) v)
      (hz.low (by omega) h)

end Recovery

end NashFacets
