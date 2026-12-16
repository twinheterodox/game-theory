module

public import NashFacets.Vertex

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


def embed (x : Profile ι ℝ) : Profile ι ℂ := fun j => x j

omit [Fintype ι] in
theorem embed_update (x : Profile ι ℝ) (j : ι) (u : ℝ) :
    embed (update x j u) = update (embed x) j (u : ℂ) := by
  funext k
  by_cases h : k = j
  · subst k; simp [embed]
  · simp [embed,h]

end Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem Fits.fix_one {s : Finset ι} {f : Profile ι ℝ → ℝ} {j : ι} (hf : Fits (insert j s) f)
    (v : ℝ) : Fits s (fun x => f (update x j v)) := by
  constructor
  · intro x k
    by_cases e : k = j
    · subst k; simp only [update_idem]; ring
    · have ht := hf.1 (update x j v) k
      simpa only [update_of_ne e,update_comm (Ne.symm e)] using ht
  · intro k hk x u
    dsimp only
    by_cases e : k = j
    · subst k; rw [update_idem]
    · rw [update_comm e, hf.2 k (by simp [e,hk])]

theorem Fits.empty {f : Profile ι ℝ → ℝ} (hf : Fits ∅ f) (x y : Profile ι ℝ) : f x = f y := by
  have ht (s : Finset ι) : f (fun i => if i ∈ s then y i else x i) = f x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have he : (fun j => if j ∈ insert i s then y j else x j) =
          update (fun j => if j ∈ s then y j else x j) i (y i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [hj]
      rw [he,hf.2 i (notMem_empty _),ih]
  simpa using (ht univ).symm

namespace Recovery

theorem weight_opp (i : ι) : (∑ j ∈ opp i, wt (j,false)) = D i := by
  funext j
  simp [D,Finset.sum_apply,wt,Pi.single_apply,opp,Ne,ite_not]

theorem to_form (s : Finset ι) {f : Profile ι ℝ → ℝ} (hf : Fits s f) :
    ∃ p : RingP ι, Form (∑ j ∈ s, wt (j,false)) p ∧
      ∀ x : Profile ι ℝ, eval (front (embed x)) p = (f x : ℂ) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨C (f 0 : ℂ),?_,?_⟩
    · rw [sum_empty]
      exact isWeightedHomogeneous_C _ _
    · intro x
      rw [eval_C,hf.empty 0 x]
  | @insert j s hj ih =>
    obtain ⟨p,hp,ep⟩ := ih (hf.fix_one 0)
    obtain ⟨q,hq,eq⟩ := ih (hf.fix_one 1)
    refine ⟨X (j,false) * p + X (j,true) * (q-p),?_,?_⟩
    · rw [sum_insert hj]
      exact ((isWeightedHomogeneous_X ℂ wt (j,false)).mul hp).add
        ((isWeightedHomogeneous_X ℂ wt (j,true)).mul (hq.sub hp))
    · intro x
      rw [map_add,map_mul,map_mul,map_sub, eval_X, eval_X, ep,eq,hf.1 x j]
      simp [front,point,embed]
      ring

def Models (f : System ι ℝ) (p : ι → RingP ι) :=
  ∀ i x, base p i (embed x) = (f i x : ℂ)

theorem represent {f : System ι ℝ} (hf : Along opp f) :
    ∃ p : ι → RingP ι, InDegrees p ∧ Models f p := by
  choose p hp he using fun i => to_form _ (hf i)
  exact ⟨p,fun i => weight_opp i ▸ hp i,he⟩

theorem Models.simple {f : System ι ℝ} {p : ι → RingP ι} (hp : Models f p)
    {x : Profile ι ℝ} (hx : Simple f x) : Simple (base p) (embed x) := by
  constructor
  · intro i; rw [hp,hx.1,Complex.ofReal_zero]
  · have he : jac (base p) (embed x) = Complex.ofRealHom.mapMatrix (jac f x) := by
      ext i j
      change slope (base p i) (embed x) j = Complex.ofReal (slope (f i) x j)
      have h0 := embed_update x j 0
      have h1 := embed_update x j 1
      rw [Complex.ofReal_zero] at h0
      rw [Complex.ofReal_one] at h1
      rw [slope,← h0,← h1,hp,hp,slope,Complex.ofReal_sub]
    rw [jac_det,he,← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr (jac_det.mp hx.2)

end Recovery

end NashFacets
