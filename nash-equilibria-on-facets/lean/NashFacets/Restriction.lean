module

public import NashFacets.Pivot

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Trio

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {i j k : ι} {x y p : Profile ι ℝ} {S : Finset ι} {f : System ι ℝ}
    {s : Face ι} {b : Bool}

def Within (S : Finset ι) (p x : Profile ι ℝ) := ∀ r ∉ S, x r = p r

structure Local (S : Finset ι) (p : Profile ι ℝ) (s : Face ι)
    (f : System ι ℝ) (x : Profile ι ℝ) : Prop where
  fixed : Within S p x
  reg : Regular s f x
  witness : ∃ σ, Pivot s f x σ ∧ ∀ r ∈ S, σ r ∈ S

def Occupied (S : Finset ι) (p : Profile ι ℝ) (f : System ι ℝ) (i : ι) (b : Bool) :=
  ∃ x, Local S p (facet i b) f x

def Both (S : Finset ι) (p : Profile ι ℝ) (f : System ι ℝ) :=
  ∃ x y, Local S p inside f x ∧ Local S p inside f y ∧ x ≠ y

def array (p : Profile ι ℝ) (f : System ι ℝ) (i j k : ι) (t u : ℝ) :=
  f i (update (update p j t) k u)

omit [Fintype ι] in
theorem Within.change (h : Within S p x) (hi : i ∈ S) (t : ℝ) :
    Within S p (update x i t) := by
  intro r hr
  rw [update_of_ne (show r ≠ i from fun he => hr (he.symm ▸ hi)),h r hr]

theorem eval_array (hf : Along opp f) (h : Within S p x) (hs : S = {i,j,k}) (hne : j ≠ k) :
    f i x = array p f i j k (x j) (x k) := by
  apply (hf i).congr
  intro r hr
  by_cases hrj : r = j
  · rw [hrj,update_of_ne hne,update_self]
  by_cases hrk : r = k
  · rw [hrk,update_self]
  rw [update_of_ne hrk,update_of_ne hrj]
  exact h r (by simp [hs,hrj,hrk,(mem_erase.mp hr).1])

theorem array_left (hf : Along opp f) (p : Profile ι ℝ) (i : ι) (hne : j ≠ k) (u : ℝ) :
    affine fun t => array p f i j k t u := by
  have he : (fun t => array p f i j k t u) = fun t => f i (update (update p k u) j t) :=
    funext fun t => congrArg (f i) (update_comm hne t u p)
  rw [he]
  exact (hf i).1.section_affine _ _

theorem array_right (hf : Along opp f) (p : Profile ι ℝ) (i j k : ι) (t : ℝ) :
    affine (array p f i j k t) :=
  (hf i).1.section_affine _ _

theorem linear_array (hf : Along opp f) (p : Profile ι ℝ) (i : ι) (hne : j ≠ k) :
    ∃ a b : ℝ → ℝ, affine a ∧ affine b ∧
      ∀ t u, array p f i j k t u = a t + b t * u := by
  let F := array p f i j k
  refine ⟨fun t => F t 0,fun t => F t 1 - F t 0,array_left hf p i hne 0,?_,?_⟩
  · intro t
    have h0 : F t 0 = mix (F 0 0) (F 1 0) t := array_left hf p i hne 0 t
    have h1 : F t 1 = mix (F 0 1) (F 1 1) t := array_left hf p i hne 1 t
    dsimp only
    rw [h0,h1]
    unfold mix
    ring
  · intro t u
    have he : F t u = mix (F t 0) (F t 1) u := array_right hf p i j k t u
    change F t u = _
    rw [he]
    unfold mix
    ring

theorem bilinear_array (hf : Along opp f) (p : Profile ι ℝ) (i : ι) (hne : j ≠ k) :
    ∃ l m n d : ℝ, ∀ t u, array p f i j k t u = payoff l m n d t u := by
  obtain ⟨a,b,ha,hb,he⟩ := linear_array hf p i hne
  refine ⟨a 0,a 1 - a 0,b 0,b 1 - b 0,fun t u => ?_⟩
  rw [he,ha t,hb t]
  unfold mix payoff
  ring

theorem affine_form (hf : Along opp f) (p : Profile ι ℝ) (hs : S = {i,j,k}) (hne : j ≠ k) :
    ∃ a b : ℝ → ℝ, affine a ∧ affine b ∧
      ∀ x, Within S p x → f i x = a (x j) + b (x j) * x k := by
  obtain ⟨a,b,ha,hb,he⟩ := linear_array hf p i hne
  exact ⟨a,b,ha,hb,fun x h => (eval_array hf h hs hne).trans (he _ _)⟩

end Trio

end NashFacets
