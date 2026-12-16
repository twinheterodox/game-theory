module

public import NashFacets.Capacity

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


abbrev Game (ι : Type) := ι → (ι → Bool) → ℝ

def action (b : Bool) : ℝ := if b then 1 else 0

def mass (b : ι → Bool) (x : Profile ι ℝ) : ℝ :=
  ∏ j, if b j then x j else (1 - x j)

theorem mass_multi (b : ι → Bool) : Multi (mass b) := by
  intro x j
  let w (x : Profile ι ℝ) (i : ι) := if b i then x i else 1 - x i
  have he (v : ℝ) : mass b (update x j v) =
      (if b j then v else 1 - v) * ∏ i ∈ opp j, w x i := by
    change ∏ i, w (update x j v) i = _
    rw [← mul_prod_erase _ _ (mem_univ j)]
    congr 1
    · simp [w]
    · exact prod_congr rfl fun i hi => by rw [show w (update x j v) i = w x i by
        simp [w, (mem_erase.mp hi).1]]
  rw [he,he]
  have hx := he (x j)
  rw [update_eq_self] at hx
  rw [hx]
  split <;> ring

omit [Fintype ι] in
theorem Multi.fix {f : Profile ι ℝ → ℝ} (h : Multi f) (i : ι) (v : ℝ) :
    Multi (fun x => f (update x i v)) := by
  intro x j
  by_cases he : j = i
  · subst j
    simp only [update_idem]
    ring
  · dsimp only
    rw [update_comm he, update_comm he]
    simpa [he] using h (update x i v) j

def rows (u : Game ι) : System ι ℝ := fun i x =>
  ∑ b : ι → Bool, (u i (update b i true) - u i (update b i false)) * mass b (update x i 0)

theorem rows_fit (u : Game ι) : Along opp (rows u) := by
  intro i
  constructor
  · intro x j
    unfold rows
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have he := (mass_multi b).fix i 0 x j
    dsimp only at he
    rw [he]
    ring
  · intro j hj x v
    obtain rfl : j = i := by simpa [opp] using hj
    simp [rows]

theorem rows_smooth : SmoothFamily (@rows ι _ _) := by
  refine ⟨fun u i => (rows_fit u i).1,contDiff_pi.mpr fun i => ?_⟩
  unfold vector rows
  apply ContDiff.sum
  intro b _
  apply ContDiff.mul
  · fun_prop
  · exact ((mass_multi b).fix i 0).smooth.comp contDiff_snd

omit [DecidableEq ι] in
theorem mass_vertex (b c : ι → Bool) :
    mass b (action ∘ c) = if c = b then 1 else 0 := by
  split
  · subst c
    apply prod_eq_one
    intro i _
    cases h : b i <;> simp [action,h]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hc : c i <;> cases hb : b i <;> simp_all [action]

theorem rows_vertex (u : Game ι) (i : ι) (c : ι → Bool) :
    rows u i (action ∘ c) = u i (update c i true) - u i (update c i false) := by
  have he : update (action ∘ c) i 0 = action ∘ update c i false := by
    funext j
    by_cases h : j = i <;> simp [h,action]
  simp [rows,he,mass_vertex,mul_ite]

theorem Multi.ext_vertices {f g : Profile ι ℝ → ℝ} (hf : Multi f) (hg : Multi g)
    (he : ∀ c : ι → Bool, f (action ∘ c) = g (action ∘ c)) : f = g := by
  have h (S : Finset ι) (x : Profile ι ℝ) (hx : ∀ i ∉ S, ∃ b, x i = action b) :
      f x = g x := by
    induction S using Finset.induction_on generalizing x with
    | empty =>
      choose c hc using (fun i => hx i (notMem_empty _))
      rw [show x = action ∘ c from funext hc, he]
    | @insert i S hi ih =>
      have hv (b : Bool) : f (update x i (action b)) = g (update x i (action b)) := by
        refine ih _ fun j hj => ?_
        by_cases h : j = i
        · exact ⟨b,by rw [h,update_self]⟩
        · rw [update_of_ne h]
          exact hx _ (by simp [h,hj])
      rw [hf x i,hg x i,show f (update x i 0) = _ from hv false,
        show f (update x i 1) = _ from hv true]
      rfl
  exact funext fun x => h univ x (by simp)

def tabulate (f : System ι ℝ) : Game ι :=
  fun i b => if b i then f i (action ∘ b) else 0

def RationalGame (u : Game ι) := ∀ i b, ∃ a : ℚ, (a : ℝ) = u i b

theorem tabulate_rows {f : System ι ℝ} (hf : Along opp f) : rows (tabulate f) = f := by
  funext i
  refine Multi.ext_vertices (rows_fit _ i).1 (hf i).1 fun c => ?_
  have he : action ∘ update c i true = update (action ∘ c) i 1 := by
    funext j
    by_cases h : j = i <;> simp [h,action]
  rw [rows_vertex]
  simp only [tabulate,update_self,ite_true,Bool.false_eq_true,ite_false,sub_zero,he]
  exact (hf i).2 i (by simp [opp]) _ _

end NashFacets
