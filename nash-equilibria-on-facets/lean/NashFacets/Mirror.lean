module

public import NashFacets.Repeat

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {i k : ι} {σ : Equiv.Perm ι}
open Equiv

def mirror (i k : ι) (σ : Equiv.Perm ι) := swap i k * σ * swap i k

def extendAt (i k : ι) (σ : Equiv.Perm ι) := swap i k * σ

omit [Fintype ι] in
theorem mirror_inv (i k : ι) (σ : Equiv.Perm ι) : mirror k i (mirror i k σ) = σ := by
  unfold mirror
  rw [swap_comm k i, ← mul_assoc,← mul_assoc,swap_mul_self,one_mul,mul_assoc,swap_mul_self,mul_one]

omit [Fintype ι] in
theorem FacetPerm.flip (h : FacetPerm i σ) (k : ι) : FacetPerm k (mirror i k σ) := by
  intro j
  change swap i k (σ (swap i k j)) = j ↔ j = k
  have he (x y : ι) : swap i k x = y ↔ x = swap i k y :=
    ⟨fun h => by rw [← h,swap_apply_self],fun h => by rw [h,swap_apply_self]⟩
  rw [he,h _,he,swap_apply_left]

omit [Fintype ι] in
theorem FacetPerm.extend (h : FacetPerm i σ) (hne : i ≠ k) : FreePerm (extendAt i k σ) := by
  intro j
  change swap i k (σ j) ≠ j
  intro he
  have hj : σ j = swap i k j := (swap_apply_self i k (σ j)).symm.trans (congrArg (swap i k) he)
  by_cases hji : j = i
  · subst j; rw [h.fix,swap_apply_left] at hj; exact hne hj
  by_cases hjk : j = k
  · subst j; rw [swap_apply_right] at hj; exact h.ne hji hj
  rw [swap_apply_of_ne_of_ne hji hjk] at hj
  exact hji ((h j).mp hj)

omit [Fintype ι] in
theorem FacetPerm.preimage (h : FacetPerm i σ) (hne : i ≠ k) :
    ∃ j, σ j = k ∧ j ≠ i ∧ j ≠ k ∧ mirror i k σ j = i := by
  obtain ⟨j,hj⟩ := σ.surjective k
  have hn : j ≠ i := by rintro rfl; exact hne (h.fix.symm.trans hj)
  have hn' : j ≠ k := by rintro rfl; exact hn ((h j).mp hj)
  refine ⟨j,hj,hn,hn',?_⟩
  simp [mirror,swap_apply_of_ne_of_ne hn hn',hj]

def count (s : Face ι) (f : System ι ℝ) := Nat.card {x // Regular s f x}

def sides (i : ι) (f : System ι ℝ) := count (facet i false) f + count (facet i true) f

def total (P : Finset ι) (f : System ι ℝ) :=
  count inside f + ∑ i ∈ P, sides i f

variable {s : Face ι} {f : System ι ℝ}

theorem regular_finite (hf : Along opp f) (s : Face ι) : Finite {x // Regular s f x} := by
  have := simple_finite (equations_fit s hf)
  exact Finite.of_injective (fun x : {x // Regular s f x} =>
    (⟨x.val,x.property.1⟩ : SimpleSet (equations s f)))
    (fun _ _ e => Subtype.ext (congrArg (fun z : SimpleSet (equations s f) => z.val) e))

theorem count_attains (hf : Along opp f) (s : Face ι) : Attains s f (count s f) := by
  have := regular_finite hf s
  let e := (Finite.equivFin {x // Regular s f x}).symm
  exact ⟨Subtype.val ∘ e,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩

theorem Attains.le_count {n : ℕ} (h : Attains s f n) (hf : Along opp f) : n ≤ count s f := by
  have := regular_finite hf s
  obtain ⟨p,hp,hr⟩ := h
  let q : Fin n → {x // Regular s f x} := fun i => ⟨p i,hr i⟩
  simpa only [Nat.card_fin,count] using Nat.card_le_card_of_injective q
    (fun _ _ e => hp (congrArg Subtype.val e))

theorem Full.count_eq (h : Full s f) (hf : Along opp f) :
    count s f = numDerangements (mixers s).card :=
  le_antisymm ((count_attains hf s).bound hf) (Attains.le_count h hf)

open Classical in
def permutations (s : Face ι) := univ.filter fun σ : Equiv.Perm ι => ∀ i, σ i ∈ allowed s i

@[simp] theorem mem_permutations : σ ∈ permutations s ↔ ∀ i, σ i ∈ allowed s i := by
  simp [permutations]

theorem card_permutations (s : Face ι) : (permutations s).card = numDerangements (mixers s).card := by
  classical
  rw [← capacity_support,capacity,Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun σ : Equiv.Perm ι => ∀ i, σ i ∈ allowed s i)).symm

def fixes (i : ι) := permutations (facet i false)

@[simp] theorem mem_fixes : σ ∈ fixes i ↔ FacetPerm i σ := mem_permutations.trans facet_perm

@[simp] theorem card_fixes (i : ι) : (fixes i).card = numDerangements (Fintype.card ι - 1) := by
  rw [fixes,card_permutations,facet_size]

end NashFacets
