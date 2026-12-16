module

public import NashFacets.Weights

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Cube

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]


abbrev Family (ι R : Type) := Table ι (Chain ι R)

def Coherent (p : ι → R) (d : Axes ι R) (r : Chain ι R)
    (a : Family ι R) (s : Finset ι) (v : Mask ι) :=
  bd p (a s v) = delta d a s v + aug d r s v

def Through (p : ι → R) (d : Axes ι R) (r : Chain ι R)
    (a : Family ι R) (n : ℕ) :=
  ∀ s : Finset ι, s.card ≤ n → ∀ v, Coherent p d r a s v

def Tower (p : ι → R) (d : Axes ι R) (r : Chain ι R) :=
  ∃ a : Family ι R, ∀ s v, Coherent p d r a s v

variable {p : ι → R} {d : Axes ι R} {r : Chain ι R} {a : Family ι R}
    {s : Finset ι} {n : ℕ}

theorem Coherent.scale_by {v : Mask ι} (h : Coherent p d r a s v) (e : Axes ι R) :
    Coherent p (d*e) r (scale e a) s v := by
  unfold Coherent at h ⊢
  rw [scale_delta,scale_aug]
  unfold scale
  rw [bd_scale,h,smul_add]

theorem Tower.scale_by (h : Tower p d r) (e : Axes ι R) : Tower p (d*e) r := by
  obtain ⟨b,hb⟩ := h
  exact ⟨scale e b,fun t v => (hb t v).scale_by e⟩

theorem Through.cycle (h : Through p d r a n) (hs : s.card ≤ n+1) (v : Mask ι) :
    bd p (delta d a s v) = 0 := by
  rw [delta_bd]
  have he : delta d (fun t w => bd p (a t w)) s v = delta d (delta d a) s v := by
    refine sum_congr rfl fun i hi => ?_
    have ht : (fun w => bd p (a (s.erase i) w)) =
        delta d a (s.erase i) + aug d r (s.erase i) :=
      funext fun w => h _ (by rw [card_erase_of_mem hi];omega) w
    dsimp only
    rw [ht]
    have hw := edge_aug d s v r hi
    have hadd (f g : Mask ι → Chain ι R) : edge d i (f+g) v =
        edge d i f v + edge d i g v := by
      simp only [edge,Pi.add_apply,smul_add]
      abel
    rw [hadd,hw,add_zero]
  rw [he,delta_delta]
  rfl

theorem Through.extend (h : Through p d r a n) (e : Axes ι R)
    (he : ∀ t : Finset ι, t.Nonempty → ∀ v, ∃ q : ι → R, ∑ j, q j * p j = mass e t v) :
    ∃ b, Through p (d*e) r b (n+1) := by
  classical
  have ha (t : Finset ι) (ht : t.card = n+1) (v) :
      ∃ y, bd p y = mass e t v • delta d a t v := by
    obtain ⟨q,hq⟩ := he t (card_pos.mp (by omega)) v
    exact ⟨cone q (delta d a t v), by rw [bd_cone p q (h.cycle ht.le v),hq]⟩
  choose c hc using ha
  let b : Family ι R := fun t v =>
    if ht : t.card = n+1 then c t ht v else scale e a t v
  refine ⟨b, fun t ht v => ?_⟩
  have hd : delta (d*e) b t v = mass e t v • delta d a t v := by
    rw [← scale_delta]
    apply sum_congr rfl
    intro i hi
    have hui : (t.erase i).card ≠ n+1 := by rw [card_erase_of_mem hi]; omega
    have heq : b (t.erase i) = scale e a (t.erase i) := by funext w; simp [b,hui]
    rw [heq]
  unfold Coherent
  rw [hd]
  by_cases hh : t.card = n+1
  · have ht' : t ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
    rw [show b t v = c t hh v by simp [b,hh],hc,aug,ite_eq_right ht',add_zero]
  · rw [show b t v = scale e a t v by simp [b,hh],← scale_delta]
    exact (h t (by omega) v).scale_by e

theorem build_tower (p : ι → R) (d : Axes ι R) (r : Chain ι R)
    (h₀ : ∀ v, ∃ y, bd p y = mass d ∅ v • r)
    (hu : ∀ t : Finset ι, t.Nonempty → ∀ v, ∃ q : ι → R, ∑ j, q j * p j = mass d t v) :
    Tower p (d ^ (Fintype.card ι + 1)) r := by
  have ht (k : ℕ) : ∃ a, Through p (d^(k+1)) r a k := by
    induction k with
    | zero =>
      choose u h using h₀
      rw [zero_add,pow_one]
      refine ⟨fun _ v => u v,fun t ht v => ?_⟩
      have he : t = ∅ := card_eq_zero.mp (by omega)
      subst t
      simpa only [Coherent,delta,Finset.sum_empty,zero_add,aug,ite_true] using h v
    | succ k ih =>
      obtain ⟨b,hb⟩ := ih
      rw [pow_succ _ (k+1)]
      exact hb.extend d hu
  obtain ⟨b,hb⟩ := ht (Fintype.card ι)
  exact ⟨b,fun t => hb t (card_le_univ _)⟩

end Cube

end NashFacets
