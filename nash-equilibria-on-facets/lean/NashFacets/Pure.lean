module

public import NashFacets.Cover
public import NashFacets.Transfer

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Cube
variable {I : Type} [Fintype I] [Nonempty I] {x : I → Profile ι ℂ} {p : ι → RingP ι}

def pureAxes (ι : Type) (n : ℕ) : Axes ι (RingP ι) := fun j b => X (j,b)^n

def atom {R : Type} [CommRing R] (ι : Type) [DecidableEq ι] (r : R) : Chain ι R :=
  fun t => if t = ∅ then r else 0

omit [DecidableEq ι] [Nonempty I] in
theorem replaces (x : I → Profile ι ℂ) (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ j, ∃ a b c : RingP ι, pureAxes ι n j false = a*(denom x ^ k) j false ∧
      pureAxes ι n j true = b*(denom x ^ k) j false + c*(denom x ^ k) j true := by
  let J (j : ι) := Ideal.span {denom x j false ^ k,denom x j true ^ k}
  have hc (j : ι) : ∃ m : ℕ, X (j,true) ^ m ∈ J j := by
    refine power_mem (J j) _ ?_
    intro y hy
    have hz (b : Bool) : eval y (denom x j b) = 0 := by
      have h : eval y (denom x j b ^ k) = 0 := hy _ (Ideal.subset_span (by cases b <;> simp))
      rw [map_pow] at h
      exact by_contra fun hn => pow_ne_zero k hn h
    obtain ⟨w,hw⟩ := denom_remainder x j
    have he := congrArg (MvPolynomial.eval y) hw
    rw [map_pow,map_add,map_mul,hz,hz,mul_zero,zero_add] at he
    exact by_contra fun hn => pow_ne_zero _ hn he
  choose m hm using hc
  let n := k + univ.sup m + 1
  refine ⟨n,by omega,fun j => ?_⟩
  have ht : X (j,true) ^ n ∈ J j :=
    (J j).mem_of_dvd (pow_dvd_pow _ ((le_sup (f := m) (mem_univ j)).trans (by omega))) (hm j)
  obtain ⟨b,c,he⟩ := Ideal.mem_span_pair.mp ht
  obtain ⟨a,ha⟩ := pow_dvd_pow (coord j false) (show k ≤ n by omega)
  exact ⟨a,b,c,ha.trans (mul_comm _ _),he.symm⟩

variable {i : ι} {r : RingP ι}

theorem Maximal.uniform (h : Maximal p x) (hr : Form (D i) r)
    (hz : ∀ a, eval (front (x a)) r = 0) :
    ∃ k : ℕ, (∀ v, mass (denom x ^ k) ∅ v * r ∈ rowsIdeal p) ∧
      ∀ t : Finset ι, t.Nonempty → ∀ v, mass (denom x ^ k) t v ∈ rowsIdeal p := by
  classical
  let J (v : Mask ι) := if finitePatch v then force (rowsIdeal p) r else rowsIdeal p
  have hJ (v : Mask ι) : ∃ l : ℕ, vertex (denom x) v ^ l ∈ J v := by
    dsimp [J]
    split
    · exact h.local_target hr hz v
    · exact h.local_unit ‹_›
  choose l hl using hJ
  let k := univ.sup l
  have hd (v : Mask ι) : vertex (denom x ^ k) v ∈ J v := by
    have he : vertex (denom x ^ k) v = vertex (denom x) v ^ k := by
      simp only [vertex,Pi.pow_apply,prod_pow]
    rw [he]
    exact (J v).mem_of_dvd (pow_dvd_pow _ (le_sup (mem_univ v))) (hl v)
  refine ⟨k,fun v => ?_,fun t ht v => ?_⟩
  · have he : mass (denom x ^ k) ∅ v = vertex (denom x ^ k) v := by simp [mass,vertex]
    rw [he]
    specialize hd v
    dsimp [J] at hd
    split at hd
    · exact hd
    · exact (rowsIdeal p).mul_mem_right _ hd
  · obtain ⟨j,hj⟩ := ht
    let w := update v j true
    have hn : ¬ finitePatch w := fun hh => by simpa [w] using hh j
    have he : vertex (denom x ^ k) w ∈ rowsIdeal p := by simpa only [J,ite_eq_right hn] using hd w
    apply (rowsIdeal p).mem_of_dvd _ he
    unfold mass vertex
    apply prod_dvd_prod_of_dvd
    intro a _
    split
    · cases w a
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
    · have hne : a ≠ j := fun e => ‹a ∉ t› (e.symm ▸ hj)
      rw [show w a = v a from update_of_ne hne _ _]

theorem Maximal.tower (h : Maximal p x) (hr : Form (D i) r)
    (hz : ∀ a, eval (front (x a)) r = 0) :
    ∃ n, 0 < n ∧ Tower p (pureAxes ι n) (atom ι r) := by
  obtain ⟨k,hk,hu⟩ := h.uniform hr hz
  let d := denom x ^ k
  have h0 (v) : ∃ y, bd p y = mass d ∅ v • atom ι r := by
    obtain ⟨q,hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hk v)
    have he : bd p (atom ι (1 : RingP ι)) = 0 := by
      ext t
      simp [bd,cut,atom]
    refine ⟨cone q (atom ι 1),?_⟩
    rw [bd_cone p q he,hq]
    funext t
    by_cases ht : t = ∅ <;> simp [atom,ht,d]
  have H := build_tower p d (atom ι r) h0 (fun t ht v =>
    Ideal.mem_span_range_iff_exists_fun.mp (hu t ht v))
  unfold d at H
  rw [← pow_mul] at H
  obtain ⟨n,hn,he⟩ := replaces x (k*(Fintype.card ι+1))
  exact ⟨n,hn,H.change_all he⟩

end Recovery

end NashFacets
