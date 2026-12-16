module

public import NashFacets.Isolate

@[expose] public section
noncomputable section
namespace NashFacets
open Function

open Filter Set
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Face ι} {f : System ι ℝ} {x y : Profile ι ℝ} {u : Game ι}


def AllRegular (f : System ι ℝ) := ∀ s x, Nash s f x → Regular s f x

omit [Fintype ι] [DecidableEq ι] in
theorem Nash.box (h : Nash s f x) : x ∈ Icc (0:Profile ι ℝ) 1 := by
  suffices H : ∀ i, 0 ≤ x i ∧ x i ≤ 1 from ⟨fun i => (H i).1,fun i => (H i).2⟩
  intro i
  have hh := h i
  cases he : s i with
  | none => rw [he] at hh; exact ⟨hh.1.le,hh.2.1.le⟩
  | some b =>
    rw [he] at hh
    cases b <;> simp [hh.1]

def Weak (s : Face ι) (f : System ι ℝ) (x : Profile ι ℝ) := ∀ i, match s i with
  | none => f i x = 0
  | some false => x i = 0 ∧ f i x ≤ 0
  | some true => x i = 1 ∧ 0 ≤ f i x

theorem at_limit (h : ∃ᶠ z : Game ι × Profile ι ℝ in 𝓝 (u,x), Nash s (rows z.1) z.2) :
    Weak s (rows u) x := by
  intro i
  let a := fun z : Game ι × Profile ι ℝ => z.2 i
  let d := fun z : Game ι × Profile ι ℝ => rows z.1 i z.2
  have ha : Continuous a := (continuous_apply i).comp continuous_snd
  have hd : Continuous d := (contDiff_pi.mp (rows_smooth (ι:=ι)).2 i).continuous
  cases he : s i with
  | none =>
    refine (isClosed_eq hd (continuous_const (y:=(0:ℝ)))).mem_of_frequently_of_tendsto
      (f:=id) (x:=(u,x)) (h.mono ?_) tendsto_id
    intro z hz
    have hh := hz i
    rw [he] at hh
    exact hh.2.2
  | some b =>
    cases b
    · refine ((isClosed_eq ha (continuous_const (y:=(0:ℝ)))).inter
        (isClosed_le hd continuous_const)).mem_of_frequently_of_tendsto
        (f:=id) (x:=(u,x)) (h.mono ?_) tendsto_id
      intro z hz
      have hh := hz i
      rw [he] at hh
      exact hh
    · refine ((isClosed_eq ha (continuous_const (y:=(1:ℝ)))).inter
        (isClosed_le continuous_const hd)).mem_of_frequently_of_tendsto
        (f:=id) (x:=(u,x)) (h.mono ?_) tendsto_id
      intro z hz
      have hh := hz i
      rw [he] at hh
      exact hh

theorem Weak.upgrade (h : Weak s f x) (hx : x ∈ Icc (0:Profile ι ℝ) 1) (hr : AllRegular f) :
    Nash s f x := by
  let t : Face ι := fun i => if x i = 0 then some false else if x i = 1 then some true else none
  have ht : Nash t f x := by
    intro i
    have hi := h i
    cases e : s i with
    | none =>
      rw [e] at hi
      have hz : f i x = 0 := hi
      unfold t
      split_ifs with h₀ h₁
      · exact ⟨h₀,hz.le⟩
      · exact ⟨h₁,hz.ge⟩
      · exact ⟨lt_of_le_of_ne (hx.1 i) (Ne.symm h₀),lt_of_le_of_ne (hx.2 i) h₁,hz⟩
    | some b =>
      rw [e] at hi
      cases b <;> simpa [t,hi.1] using hi
  have he : s = t := by
    funext i
    have hi := h i
    cases e : s i with
    | none =>
      rw [e] at hi
      have hu := (hr t x ht).2 i
      cases hti : t i with
      | none => rfl
      | some b =>
        rw [hti] at hu
        have hz : f i x = 0 := hi
        cases b <;> simp [test,hz] at hu
    | some b =>
      rw [e] at hi
      cases b <;> simp [t,hi.1]
  rwa [he]

end NashFacets
