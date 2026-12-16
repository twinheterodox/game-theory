module

public import NashFacets.Payoffs

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


abbrev Face (ι : Type) := ι → Option Bool

def inside : Face ι := fun _ => none

def facet (i : ι) (b : Bool) : Face ι := fun j => if j = i then some b else none

def mixers (s : Face ι) := univ.filter fun i => s i = none

def allowed (s : Face ι) (i : ι) := if s i = none then opp i else {i}

def equations (s : Face ι) (f : System ι ℝ) : System ι ℝ :=
  fun i x => match s i with
  | none => f i x
  | some b => x i - action b

def test (a : Option Bool) (t d : ℝ) : Prop :=
  match a with
  | none => 0 < t ∧ t < 1
  | some false => d < 0
  | some true => 0 < d

def Regular (s : Face ι) (f : System ι ℝ) (x : Profile ι ℝ) : Prop :=
  Simple (equations s f) x ∧ ∀ i, test (s i) (x i) (f i x)

def Nash (s : Face ι) (f : System ι ℝ) (x : Profile ι ℝ) : Prop :=
  ∀ i, match s i with
  | none => 0 < x i ∧ x i < 1 ∧ f i x = 0
  | some false => x i = 0 ∧ f i x ≤ 0
  | some true => x i = 1 ∧ 0 ≤ f i x

def Attains (s : Face ι) (f : System ι ℝ) (n : ℕ) :=
  ∃ p : Fin n → Profile ι ℝ, Injective p ∧ ∀ a, Regular s f (p a)

def Full (s : Face ι) (f : System ι ℝ) := Attains s f (numDerangements (mixers s).card)

variable {s : Face ι} {f : System ι ℝ} {x : Profile ι ℝ}

theorem Regular.nash (h : Regular s f x) : Nash s f x := by
  intro i
  have ht := h.2 i
  have he := h.1.1 i
  cases hi : s i with
  | none =>
    simp only [hi,test,equations] at ht he ⊢
    exact ⟨ht.1,ht.2,he⟩
  | some b =>
    cases b <;> simp [test,equations,hi,action,sub_eq_zero] at ht he ⊢ <;> exact ⟨he,ht.le⟩

omit [DecidableEq ι] in
@[simp] theorem mixers_inside : mixers (inside : Face ι) = univ := by simp [mixers,inside]

@[simp] theorem mixers_facet (i : ι) (b : Bool) : mixers (facet i b) = opp i := by
  ext j
  simp [mixers,facet,opp]

omit [DecidableEq ι] in
@[simp] theorem mixer_mem (i : ι) : i ∈ mixers s ↔ s i = none := by simp [mixers]

@[simp] theorem facet_size (i : ι) (b : Bool) :
    (mixers (facet i b)).card = Fintype.card ι - 1 := by
  rw [mixers_facet,opp,card_erase_of_mem (mem_univ _),card_univ]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem eq_inside (f : System ι ℝ) : equations inside f = f := rfl

theorem equations_fit (s : Face ι) (hf : Along opp f) : Along (allowed s) (equations s f) := by
  intro i
  cases h : s i with
  | none => unfold equations; simpa [allowed,h] using hf i
  | some b =>
    have he : equations s f i = factors {i} (fun _ => action b) := by
      funext x
      simp [equations,h,factors]
    rw [he,allowed, ite_eq_right (by simp [h])]
    exact factors_fits _ _

theorem allowed_iff (σ : Equiv.Perm ι) :
    (∀ i, σ i ∈ allowed s i) ↔ (∀ i, σ i ≠ i ↔ i ∈ mixers s) := by
  apply forall_congr'
  intro i
  simp only [mixer_mem, allowed,opp]
  split <;> simp_all

theorem capacity_support (s : Face ι) :
    capacity (allowed s) = numDerangements (mixers s).card := by
  let S := mixers s
  have h (σ : Matchings (allowed s)) := (allowed_iff σ.val).mp σ.property
  have hv (σ : Matchings (allowed s)) (i : ι) : σ.val i ∈ S ↔ i ∈ S := by
    change σ.val i ∈ mixers s ↔ i ∈ mixers s
    rw [← h σ (σ.val i), ← h σ i, ne_eq, σ.val.injective.eq_iff]
  let e : Matchings (allowed s) ≃ Matchings (@opp ↥S _ _) := {
    toFun := fun σ => ⟨σ.val.subtypePerm (hv σ),fun i => mem_erase.mpr
      ⟨fun he => (h σ i).mpr i.property (congrArg Subtype.val he),mem_univ _⟩⟩
    invFun := fun τ => ⟨Equiv.Perm.ofSubtype τ.val, (allowed_iff _).mpr fun i => by
      change Equiv.Perm.ofSubtype τ.val i ≠ i ↔ i ∈ S
      by_cases hi : i ∈ S
      · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
        exact iff_of_true (fun he => (mem_erase.mp (τ.property ⟨i,hi⟩)).1 (Subtype.ext he)) hi
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
        simp [hi]⟩
    left_inv := fun σ => Subtype.ext (Equiv.Perm.ofSubtype_subtypePerm (hv σ)
      fun i => (h σ i).mp)
    right_inv := fun τ => by
      apply Subtype.ext
      ext i
      change Equiv.Perm.ofSubtype τ.val i.val = (τ.val i).val
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ i.property]
  }
  rw [capacity,Nat.card_congr e,← capacity,derangement_capacity,Fintype.card_coe]

theorem Attains.bound {k : ℕ} (h : Attains s f k) (hf : Along opp f) :
    k ≤ numDerangements (mixers s).card := by
  obtain ⟨p,hp,hr⟩ := h
  rw [← capacity_support]
  exact zeros_bound (equations_fit _ hf) hp fun a => (hr a).1

end NashFacets
