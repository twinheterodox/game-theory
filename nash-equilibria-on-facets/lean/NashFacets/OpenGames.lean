module

public import NashFacets.Support
public import NashFacets.Exhaust

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {s : Face ι} {f : System ι ℝ} {x : Profile ι ℝ} {u : Game ι}

open Filter
open scoped Topology

theorem smooth_equations (s : Face ι) : SmoothFamily (fun u : Game ι => equations s (rows u)) := by
  refine ⟨fun g i => (equations_fit _ (rows_fit g) i).1,contDiff_pi.mpr fun i => ?_⟩
  cases h : s i with
  | none =>
    simpa [equations,h,vector] using contDiff_pi.mp (rows_smooth (ι := ι)).2 i
  | some b =>
    simp only [vector,equations,h]
    fun_prop

theorem Regular.persist (h : Regular s (rows u) x) :
    ∃ q : Game ι → Profile ι ℝ, q u = x ∧ ContinuousAt q u ∧
      ∀ᶠ g in 𝓝 u, Regular s (rows g) (q g) := by
  obtain ⟨q,hq,hc,hs⟩ := h.1.local_family (smooth_equations s)
  refine ⟨q,hq,hc,hs.and (eventually_all.mpr fun i => ?_)⟩
  have hi := h.2 i
  rw [← hq] at hi
  have hd : ContinuousAt (fun g => rows g i (q g)) u :=
    (contDiff_pi.mp (rows_smooth (ι := ι)).2 i).continuous.continuousAt.comp
      (continuousAt_id.prodMk hc)
  have hx : ContinuousAt (fun g => q g i) u := (continuous_apply i).continuousAt.comp hc
  cases he : s i with
  | none =>
    rw [he] at hi
    exact (hx.tendsto.eventually_const_lt hi.1).and (hx.tendsto.eventually_lt_const hi.2)
  | some b =>
    rw [he] at hi
    cases b
    · exact hd.tendsto.eventually_lt_const hi
    · exact hd.tendsto.eventually_const_lt hi

theorem Attains.persist {n : ℕ} (h : Attains s (rows u) n) :
    ∀ᶠ g in 𝓝 u, Attains s (rows g) n := by
  obtain ⟨p,hp,hr⟩ := h
  choose q hq hc hs using fun i => (hr i).persist
  have hi : Injective fun i => q i u := by simpa only [hq] using hp
  filter_upwards [eventually_inj hi hc,eventually_all.mpr hs] with y hiy hy
  exact ⟨fun i => q i y,hiy,hy⟩

theorem open_attains (s : Face ι) (n : ℕ) : IsOpen {u : Game ι | Attains s (rows u) n} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Attains.persist h

theorem persist_all (u : Game ι) :
    ∀ᶠ g in 𝓝 u, ∀ s, Full s (rows u) → Full s (rows g) := by
  refine eventually_all.mpr fun s => ?_
  by_cases h : Full s (rows u)
  · exact (Attains.persist h).mono fun _ hy _ => hy
  · exact Eventually.of_forall fun _ hu => absurd hu h

theorem Full.all_regular (h : Full s f) (hf : Along opp f)
    (hp : 0 < numDerangements (mixers s).card) (hx : ∀ i, equations s f i x = 0) :
    Regular s f x := by
  obtain ⟨p,hp',hr⟩ := h
  have := Fin.pos_iff_nonempty.mp hp
  obtain ⟨i,rfl⟩ := exhaust (equations_fit _ hf) hp' (fun i => (hr i).1)
    (by rw [capacity_support,Nat.card_fin]) hx
  exact hr i

theorem full_iff_enumerate :
    Full s f ↔ ∃ p : Matchings (allowed s) → Profile ι ℝ, Injective p ∧
      ∀ i, Regular s f (p i) := by
  let e : Matchings (allowed s) ≃ Fin (numDerangements (mixers s).card) :=
    (Finite.equivFin _).trans (finCongr (capacity_support s))
  constructor
  · rintro ⟨p,hp,hr⟩
    exact ⟨p ∘ e,hp.comp e.injective,fun i => hr _⟩
  · rintro ⟨p,hp,hr⟩
    exact ⟨p ∘ e.symm,hp.comp e.symm.injective,fun i => hr _⟩

end NashFacets
