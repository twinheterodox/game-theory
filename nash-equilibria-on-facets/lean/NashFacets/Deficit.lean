module

public import NashFacets.Cycle

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Ordinary

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {q i k : ι} {x y w z : Profile ι ℝ} {f : System ι ℝ}
    {s : Face ι} {b : Bool} {σ τ : Equiv.Perm ι}

open scoped Classical
variable {P : Finset ι} {a : Token ι}

omit [Fintype ι] in
theorem insertRow_inj (q : ι) : Set.InjOn (insertRow q) {a | paired q P a} := by
  rintro ⟨i,σ⟩ (h : paired q P ⟨i,σ⟩) ⟨j,τ⟩ (g : paired q P ⟨j,τ⟩) he
  change extendAt i (σ q) σ = extendAt j (τ q) τ at he
  have hi : i = j := h.2.extOut.symm.trans ((DFunLike.congr_fun he q).trans g.2.extOut)
  subst j
  have hk : σ q = τ q := by
    have h1 : σ i = i := h.2.fixed.fix
    have h2 : τ i = i := g.2.fixed.fix
    simpa [extendAt,h1,h2] using DFunLike.congr_fun he i
  unfold extendAt at he
  rw [hk] at he
  rw [mul_left_cancel he]

theorem deficits (P : Finset ι) (hp : Except q f) (hf : Along opp f) :
    count inside f + ((pool P).filter (missing q P f)).card ≤ numDerangements (Fintype.card ι) := by
  let B := (permutations inside).filter (fun σ => ¬ Used f inside σ)
  have hle : ((pool P).filter (missing q P f)).card ≤ B.card := by
    apply card_le_card_of_injOn (insertRow q)
    · intro a ha
      have hh := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_permutations.mpr (inside_perm.mpr
        (hh.1.2.fixed.extend hh.1.2.ki.symm)),hh.2⟩
    · exact (insertRow_inj (P := P) q).mono fun _ ha => (mem_filter.mp ha).2.1
  have hc := Nat.add_le_add (count_le hp hf inside) hle
  unfold B at hc
  rw [card_filter_add_card_filter_not,card_permutations,mixers_inside,card_univ] at hc
  exact hc

def hit (f : System ι ℝ) (a : Token ι) := score f a.1 a.2
def debit (q : ι) (P : Finset ι) (f : System ι ℝ) (a : Token ι) : ℕ :=
  if missing q P f a then 1 else 0

theorem over (hp : Except q f) (hf : Along opp f) (h : paired q P a)
    (ha : hit f a = 2) (hb : 0 < hit f (turn q P a)) : debit q P f a = 1 := by
  rw [debit,ite_eq_left]
  refine ⟨h,?_⟩
  rintro ⟨z,hz⟩
  unfold hit score at ha hb
  rw [turn,ite_eq_left h] at hb
  have hx : Used f (facet a.1 false) a.2 := by split at ha <;> split at ha <;> first | assumption | omega
  have hy : Used f (facet a.1 true) a.2 := by split at ha <;> split at ha <;> first | assumption | omega
  have hw : ∃ b, Used f (facet (a.2 q) b) (mirror a.1 (a.2 q) a.2) := by
    split at hb
    · exact ⟨false,by assumption⟩
    split at hb
    · exact ⟨true,by assumption⟩
    omega
  obtain ⟨b,w,hw⟩ := hw
  exact conflict hp hf h.2 hx.choose_spec hy.choose_spec hw hz

theorem cost_bound (hp : Except q f) (hf : Along opp f) (ha : a ∈ pool P) :
    let t := turn q P a
    (hit f a + cost q P a) + (hit f t + cost q P t) ≤
      (2 + debit q P f a) + (2 + debit q P f t) := by
  dsimp only
  have h1 : hit f a ≤ 2 := score_bound _ _ _
  have h2 : hit f (turn q P a) ≤ 2 := score_bound _ _ _
  by_cases h : paired q P a
  · have ht := paired_turn ha h
    have ca : cost q P a = 1 := by simp [cost,h,Ne.symm h.2.qi]
    have ct : cost q P (turn q P a) = 1 := by simp [cost,ht,Ne.symm ht.2.qi]
    rw [ca,ct]
    by_cases hsum : hit f a + hit f (turn q P a) ≤ 2
    · omega
    have ha' := fun h3 => over hp hf h h3 (by omega)
    have ht' := over hp hf ht
    rw [(turn_properties q ha).2] at ht'
    by_cases hi : hit f a = 2
    · rw [ha' hi]
      by_cases hj : hit f (turn q P a) = 2
      · rw [ht' hj (by omega)]; omega
      omega
    · rw [ht' (by omega) (by omega)]; omega
  · have ht : turn q P a = a := by simp [turn,h]
    rw [ht]
    by_cases hi : a.1 = q
    · have hh : hit f a ≤ 1 := by rw [hit,hi]; exact score_single hp hf _
      simp only [cost,hi,h,ite_true,ite_false]
      omega
    · simp only [cost,hi,h,ite_false];omega

end Ordinary

end NashFacets
