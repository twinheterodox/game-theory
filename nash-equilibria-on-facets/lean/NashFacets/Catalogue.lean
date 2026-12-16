module

public import NashFacets.Incentives
public import NashFacets.PairBound

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}

open SplitFive


def apart (u v : DataPoint) := decide (∃ i, 2*D < T * |u i - v i|)

theorem apart_sound {u v : DataPoint} (hu : x ∈ closedBall (lift D u) rad)
    (hv : x ∈ closedBall (lift D v) rad) (ha : apart u v = true) : False := by
  unfold apart at ha
  obtain ⟨i,hi⟩ := of_decide_eq_true ha
  have he : 2*(D:ℝ) < 10^12 * |(u i:ℝ) - v i| := by
    unfold T at hi
    exact_mod_cast hi
  have hs := margin hu i
  have ht := margin hv i
  rcases le_total (u i:ℝ) (v i:ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
    linarith

def validate (s : Mask) (k : ℕ) {n : ℕ} (a : Fin n → Box) : Bool :=
  decide (k ≤ n ∧ n = numDerangements (mixers s).card ∧
    ∀ j, testBox s (a j) = true ∧
    (if j.val < k then ∀ i, yes s (a j).u i = true else ∃ i, no s (a j).u i = true) ∧
    ∀ l, j < l → apart (a j).u (a l).u = true)

def Exact (s : Mask) (k : ℕ) :=
  (∀ x, Nash s specified x → Regular s specified x) ∧ count s specified = k

theorem equations_zero (h : Nash s specified x) : ∀ i, equations s specified i x = 0 := by
  intro i
  have hh := h i
  cases he : s i with
  | none => simpa [equations,he] using (show specified i x = 0 from (by rw [he] at hh; exact hh.2.2))
  | some b =>
    rw [he] at hh
    cases b <;> simp [equations,he,hh.1,action]

theorem exact_of_enumeration {k : ℕ} {p : Fin k → Point}
    (hp : Injective p) (hr : ∀ j, Regular s specified (p j))
    (he : ∀ x, Nash s specified x → ∃ j, p j = x) : Exact s k := by
  have cover (x) (h : Nash s specified x) : Regular s specified x := by
    obtain ⟨j,rfl⟩ := he x h
    exact hr j
  refine ⟨cover,le_antisymm ?_ (Attains.le_count ⟨p,hp,hr⟩ fit)⟩
  let q : Fin k → {x // Regular s specified x} := fun i => ⟨p i,hr i⟩
  have hs : Surjective q := by
    rintro ⟨z,hz⟩
    obtain ⟨i,rfl⟩ := he z hz.nash
    exact ⟨i,rfl⟩
  simpa [count] using Nat.card_le_card_of_surjective q hs


theorem of_valid {n k : ℕ} {a : Fin (n+1) → Box}
    (h : validate s k a = true) : Exact s k := by
  unfold validate at h
  obtain ⟨hk,hc,hh⟩ := of_decide_eq_true h
  choose p hp hr using fun j => witness (hh j).1
  have hne (j l) (hl : j < l) (he : p j = p l) : False :=
    apart_sound (he ▸ hp j) (hp l) ((hh j).2.2 l hl)
  have hin : Injective p := by
    intro j l he
    rcases lt_trichotomy j l with h' | h' | h'
    · exact (hne j l h' he).elim
    · exact h'
    · exact (hne l j h' he.symm).elim
  let q : Fin k → Point := fun j => p (j.castLE hk)
  refine exact_of_enumeration (p:=q) (fun j l he => Fin.ext (congrArg (@Fin.val (n+1)) (hin he))) ?_ ?_
  · intro j
    let r := j.castLE hk
    have hv := (hh r).2.1
    rw [ite_eq_left (show r.val < k from j.isLt)] at hv
    exact ⟨hr r,fun i => yes_sound (raw_test (hh r).1).init (hp r) (hv i)⟩
  · intro w hw
    have he : capacity (allowed s) = Nat.card (Fin (n+1)) := by
      rw [capacity_support,Nat.card_fin,hc]
    obtain ⟨j,rfl⟩ := exhaust (equations_fit s fit) hin hr he (equations_zero hw)
    by_cases hj : j.val < k
    · exact ⟨⟨j.val,hj⟩,rfl⟩
    have hv := (hh j).2.1
    rw [ite_eq_right hj] at hv
    obtain ⟨i,hi⟩ := hv
    exact (no_sound (raw_test (hh j).1).init (hp j) hi hw).elim

def pin (s : Mask) : DataPoint := fun i => if s i = some true then D else 0

def blocked (s : Mask) := decide (∃ i, s i = none ∧ intF D (pin s) i ≠ 0 ∧
  ∀ j, s j = none → j = i)

theorem of_blocked (h : blocked s = true) : Exact s 0 := by
  refine exact_of_enumeration (p:=Fin.elim0) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) ?_
  intro w hw
  unfold blocked at h
  obtain ⟨i,hi,hn,hu⟩ := of_decide_eq_true h
  have he : specified i (lift D (pin s)) = specified i w := by
    apply (fit i).congr
    intro j hj
    have hj' := (mem_erase.mp hj).1
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (fun hh => hj' (hu j hh))
    have hf := hw j
    rw [hb] at hf
    cases b <;> simp [lift,pin,hb,hf.1,dpos.ne']
  have hz := hw i
  rw [hi] at hz
  have hh := intF_eq (by decide : 0 < D) (pin s) i
  rw [he,show specified i w = 0 from hz.2.2,mul_zero] at hh
  exact (hn (by exact_mod_cast hh)).elim

end Cert

end NashFacets
