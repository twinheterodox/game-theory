module

public import NashFacets.BlockLabels

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x y : Profile ι ℝ} {s : Face ι}

structure Factors (c : ι → κ) where
  part : ι → κ → Profile ι ℝ → ℝ
  respects : ∀ i b, Fits ((fiber c b).erase i) (part i b)

namespace Factors
variable (g : Factors c)

def game : System ι ℝ := fun i x => ∏ b, g.part i b x

def rest (i : ι) (b : κ) (x : Profile ι ℝ) := ∏ k ∈ opp b, g.part i k x

theorem eq_mul (i : ι) (b : κ) (x : Profile ι ℝ) :
    g.game i x = g.part i b x * g.rest i b x :=
  (mul_prod_erase univ (fun k => g.part i k x) (mem_univ b)).symm

theorem rest_fixed (i j : ι) (x : Profile ι ℝ) (u : ℝ) :
    g.rest i (c j) (update x j u) = g.rest i (c j) x := by
  apply prod_congr rfl
  intro k hk
  exact (g.respects i k).2 j (by simp [Ne.symm (mem_erase.mp hk).1]) x u

theorem along : Along opp g.game := by
  intro i
  constructor
  · intro x j
    rw [g.eq_mul i (c j) x,g.eq_mul i (c j) (update x j 0),
      g.eq_mul i (c j) (update x j 1),g.rest_fixed,g.rest_fixed]
    rw [(g.respects i (c j)).1 x j]
    ring
  · intro j hj x u
    obtain rfl : j = i := by simpa [opp] using hj
    apply prod_congr rfl
    exact fun b _ => (g.respects _ b).2 _ (notMem_erase _ _) _ _

omit [Fintype κ] in
theorem part_fixed (i : ι) (b : κ) (x : Profile ι ℝ) (u : ℝ) :
    g.part i b (update x i u) = g.part i b x :=
  (g.respects i b).2 i (notMem_erase _ _) x u

theorem split_diff {i : ι} {b : κ} (hz : g.part i b x = 0) (v : Profile ι ℝ) :
    diffRow (g.game i) x v = g.rest i b x * diffRow (g.part i b) x v := by
  unfold diffRow
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : b = c j
  · subst b
    rw [slope,g.eq_mul i (c j) (update x j 1),g.eq_mul i (c j) (update x j 0),
      g.rest_fixed,g.rest_fixed,slope]
    ring
  · have hu (u : ℝ) : g.part i b (update x j u) = 0 :=
      ((g.respects i b).2 j (by simp [Ne.symm e]) x u).trans hz
    rw [slope,g.eq_mul i b (update x j 1),g.eq_mul i b (update x j 0),slope,hu,hu]
    ring

def selected (s : Face ι) (a : ι → κ) : System ι ℝ :=
  equations s (fun i => g.part i (a i))

def slots (c a : ι → κ) (s : Face ι) (i : ι) := allowed s i ∩ fiber c (a i)

omit [Fintype κ] in
theorem slots_sep (c a : ι → κ) (s : Face ι) : SeparatedRows a c (slots c a s) :=
  fun _ _ h => mem_fiber.mp (mem_inter.mp h).2

def Compatible (c a : ι → κ) (s : Face ι) := ∀ i, s i ≠ none → a i = c i

theorem selected_fits (h : Compatible c a s) : Along (slots c a s) (g.selected s a) := by
  intro i
  cases he : s i with
  | none =>
    have hs : slots c a s i = (fiber c (a i)).erase i := by
      ext j
      simp [slots,allowed,he,opp]
    rw [hs]
    unfold selected equations
    simp only [he]
    exact g.respects _ _
  | some b =>
    have hs : slots c a s i = allowed s i := by
      ext j
      simp [slots,allowed,he,h i (by simp [he])]
    have heq : g.selected s a i = equations s g.game i := by
      funext y
      simp [selected,equations,he]
    rw [hs,heq]
    exact equations_fit _ g.along _

structure Assigned (s : Face ι) (x : Profile ι ℝ) (a : ι → κ) : Prop where
  compat : Compatible c a s
  zero : ∀ i, s i = none → g.part i (a i) x = 0

theorem assign (h : Regular s g.game x) : ∃ a, g.Assigned s x a := by
  have he (i : ι) : ∃ b, (s i ≠ none → b = c i) ∧ (s i = none → g.part i b x = 0) := by
    by_cases hi : s i = none
    · have h0 : ∏ b, g.part i b x = 0 := by simpa [game,equations,hi] using h.1.1 i
      obtain ⟨b,_,hb⟩ := prod_eq_zero_iff.mp h0
      exact ⟨b,by simp [hi],fun _ => hb⟩
    · exact ⟨c i,fun _ => rfl,fun e => absurd e hi⟩
  choose a ha hb using he
  exact ⟨a,ha,hb⟩

end Factors

end NashFacets
