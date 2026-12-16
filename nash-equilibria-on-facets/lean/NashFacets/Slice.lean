module

public import NashFacets.Division

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Cube
abbrev Panels (ι : Type) := Table ι (RingP ι)

def takePart (n : ℕ) (i : ι) (b : Bool) : RingP ι →+ RingP ι :=
  if b then peel n (i,false) else -(peel n (i,true))

omit [DecidableEq ι] in
theorem signed (s : Finset ι) (i : ι) (p : RingP ι) (g : RingP ι →+ RingP ι) :
    g (sgn s i * p) = sgn s i * g p := by
  unfold sgn
  generalize (_ : Finset ι).card = k
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ,ih]

variable {n : ℕ} {i j : ι}

omit [Fintype ι] in
theorem part_edge (h : j ≠ i) (f : Mask ι → RingP ι) (v : Mask ι) :
    takePart n i (v i) (edge (pureAxes ι n) j f v) =
    edge (pureAxes ι n) j (fun w => takePart n i (w i) (f w)) v := by
  have h₁ (b c : Bool) : (i,b) ≠ (j,c) := by simp [Ne.symm h]
  cases e : v i <;> simp [edge,pureAxes,takePart,update_of_ne (Ne.symm h),e,peel_other (h₁ _ _)]
  ring

omit [Fintype ι] in
theorem part_inverse (f : Mask ι → RingP ι) (hf : ∀ w, Low n i (f w)) (v : Mask ι) :
    takePart n i (v i) (edge (pureAxes ι n) i f v) = f v := by
  have h₁ : (i,true) ≠ (i,false) := by simp
  have hu : update v i (v i) = v := update_eq_self ..
  cases e : v i
  · rw [e] at hu
    simp [edge,pureAxes,takePart,hu,peel_mul,peel_other h₁,(hf _).peel_zero]
  · rw [e] at hu
    simp [edge,pureAxes,takePart,hu,peel_mul,peel_other (Ne.symm h₁),(hf _).peel_zero]

def shrink (n : ℕ) (i : ι) (z : Panels ι) : Panels ι :=
  fun s v => if i ∈ s then 0 else sgn s i * takePart n i (v i) (z (insert i s) v)

theorem off_axis (z : Panels ι) (s : Finset ι) (hi : i ∉ s) (v : Mask ι)
    (hc : delta (pureAxes ι n) z (insert i s) v = 0)
    (hl : ∀ w, Low n i (z s w)) :
    delta (pureAxes ι n) (shrink n i z) s v = z s v := by
  let d := pureAxes ι n
  let a (j : ι) := (sgn (insert i s) j : RingP ι) * edge d j (z ((insert i s).erase j)) v
  have ht : ∑ j ∈ insert i s, a j = 0 := hc
  rw [sum_insert hi] at ht
  let g := takePart n i (v i)
  have hs : g (a i) = sgn s i * z s v := by
    unfold a
    rw [signed,sign_insert hi,ite_eq_right (lt_irrefl _),erase_insert hi]
    exact congrArg ((sgn s i : RingP ι) * ·) (part_inverse _ hl v)
  have hb : delta d (shrink n i z) s v =
      -(sgn s i * g (∑ j ∈ s, a j)) := by
    rw [map_sum,Finset.mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hji : j ≠ i := by rintro rfl; contradiction
    have hsign := sign_exchange (R := RingP ι) s _ (Ne.symm hji)
      (sign_insert hi j) (sign_erase hj i)
    dsimp only [a,g,d]
    rw [signed,part_edge hji,erase_insert_of_ne (Ne.symm hji)]
    simp only [smul_eq_mul,edge,shrink,mem_erase,hi,and_false,ite_false]
    rw [← mul_assoc (sgn s i : RingP ι),hsign]
    ring
  rw [show pureAxes ι n = d from rfl,hb]
  rw [eq_neg_of_add_eq_zero_right ht,map_neg,hs,mul_neg,neg_neg,← mul_assoc,sign_sq,one_mul]


theorem on_axis (z : Panels ι) (s : Finset ι) (hi : i ∈ s) (v : Mask ι)
    (hf : ∀ b, z s (update v i b) = z s v)
    (hd : ∀ m : ExpP ι, (z s v).coeff m ≠ 0 → m (i,true) + m (i,false) + 1 = 2*n) :
    delta (pureAxes ι n) (shrink n i z) s v = z s v := by
  rw [delta,sum_eq_single_of_mem i hi]
  · simp only [edge,pureAxes,shrink,notMem_erase,ite_false,insert_erase hi,update_self,hf,
      sign_erase hi,lt_self_iff_false,takePart,ite_true,Bool.false_eq_true,AddMonoidHom.neg_apply,
      smul_eq_mul]
    have h := both_parts hd
    have k := sign_sq (R := RingP ι) s i
    linear_combination (sgn s i : RingP ι)^2 * h + z s v * k
  · intro j _ h
    have ht : i ∈ s.erase j := mem_erase.mpr ⟨Ne.symm h, hi⟩
    simp [edge,shrink,ht]

theorem shrink_zero (z : Panels ι) (s : Finset ι) (hji : j ≠ i) (hj : j ∉ s) (v : Mask ι)
    (hz : ∀ t : Finset ι, t.card = s.card → j ∉ t → ∀ w, z t w = 0) :
    delta (pureAxes ι n) (shrink n i z) s v = 0 := by
  refine sum_eq_zero fun k hk => ?_
  by_cases h : i ∈ s.erase k
  · simp [edge,shrink,h]
  have he := hz (insert i (s.erase k))
    (by rw [card_insert_of_notMem h,card_erase_of_mem hk];have := card_pos.mpr ⟨_,hk⟩;omega)
    (by simp [hj,hji])
  simp [edge,shrink,he]

end Recovery

end NashFacets
