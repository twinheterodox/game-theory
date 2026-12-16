module

public import NashFacets.Charts
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function MvPolynomial

namespace Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι]


abbrev front (x : Profile ι ℂ) := point (fun _ => false) x

def diff (x : Profile ι ℂ) (j : ι) : RingP ι :=
  X (j,true) - C (x j) * X (j,false)

omit [Fintype ι] [DecidableEq ι] in
theorem substitute (x : Profile ι ℂ) (p : RingP ι) :
    ∃ q : RingP ι, p-q ∈ Ideal.span (Set.range (diff x)) ∧
      ∀ y : PairPoint ι, eval y q = eval (fun a => y (a.1,false) * front x a) p := by
  let I := Ideal.span (Set.range (diff x))
  have h (a : ι × Bool) : ∃ r : RingP ι, X a - r ∈ I ∧
      ∀ y : PairPoint ι, eval y r = y (a.1,false) * front x a := by
    obtain ⟨i,b⟩ := a
    cases b
    · refine ⟨X (i,false), by simp, fun y => by simp [front,point]⟩
    · refine ⟨C (x i) * X (i,false), Ideal.subset_span (Set.mem_range_self i),?_⟩
      intro y
      simp [front,point,mul_comm]
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by simp,fun y => by simp⟩
  | add p r hp hr =>
    obtain ⟨q,hq,hu⟩ := hp
    obtain ⟨b,hb,hv⟩ := hr
    refine ⟨q+b,?_,fun y => by rw [map_add,map_add,hu,hv]⟩
    rw [show p+r-(q+b) = p-q+(r-b) by ring]
    exact I.add_mem hq hb
  | mul_X p a hp =>
    obtain ⟨q,hq,hu⟩ := hp
    obtain ⟨b,hb,hv⟩ := h a
    refine ⟨q*b,?_,fun y => by rw [map_mul,map_mul,hu,hv,eval_X]⟩
    rw [show p*X a - q*b = X a*(p-q)+q*(X a-b) by ring]
    exact I.add_mem (I.mul_mem_left _ hq) (I.mul_mem_left _ hb)

theorem decompose_at {i : ι} {p : RingP ι} (hp : Form (D i) p) {x : Profile ι ℂ}
    (hz : eval (front x) p = 0) : ∃ c : ι → RingP ι, (∑ j, c j * diff x j) = p := by
  obtain ⟨q,hq,he⟩ := substitute x p
  have h : q = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [he,scale hp (front x) (fun j => y (j,false)),hz,mul_zero,map_zero]
  rw [h,sub_zero] at hq
  exact Ideal.mem_span_range_iff_exists_fun.mp hq

def ray (u x : Profile ι ℂ) : PairPoint ι := fun a => u a.1 * front x a

omit [Fintype ι] [DecidableEq ι] in
theorem eval_diff (x u y : Profile ι ℂ) (j : ι) :
    eval (ray u y) (diff x j) = u j * (y j - x j) := by
  simp [diff,ray,front,point]
  ring

open Filter
open scoped Topology

theorem entry {i : ι} {p : RingP ι} (hp : Form (D i) p) {x : Profile ι ℂ}
    (hz : eval (front x) p = 0) {c : ι → RingP ι} (hc : (∑ j, c j * diff x j) = p)
    (u : Profile ι ℂ) (j : ι) :
    eval (ray u x) (c j) * u j =
      (∏ k ∈ opp i, u k) * slope (chart (fun _ => false) p) x j := by
  let g (t : ℂ) := eval (ray u (update x j t)) (c j) * u j
  have hg : Continuous g := by
    apply Continuous.mul _ continuous_const
    apply (MvPolynomial.continuous_eval _).comp
    apply continuous_pi
    rintro ⟨k,b⟩
    cases b <;> by_cases h : k = j <;> simp [ray,front,point,h] <;> fun_prop
  have ht : Tendsto g (𝓝[≠] x j) (𝓝 (eval (ray u x) (c j) * u j)) := by
    simpa only [g,update_eq_self] using ((hg.tendsto (x j)).mono_left
      (nhdsWithin_le_nhds (s := {x j}ᶜ)))
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : t ≠ x j := ht'
  have he := congrArg (MvPolynomial.eval (ray u (update x j t))) hc
  simp only [map_sum,map_mul,eval_diff] at he
  rw [sum_eq_single j,update_self] at he
  · have hscale : eval (ray u (update x j t)) p =
        (∏ k ∈ opp i, u k) * chart (fun _ => false) p (update x j t) :=
      scale hp _ _
    have hz' : chart (fun _ => false) p x = 0 := hz
    rw [hscale,(chart_fits hp _).1.update_eq,hz',zero_add] at he
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    unfold g
    linear_combination he
  · intro k _ h
    simp [h]
  · simp

end Recovery

end NashFacets
