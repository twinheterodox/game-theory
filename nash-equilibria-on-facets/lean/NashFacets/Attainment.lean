module

public import NashFacets.Tube
public import NashFacets.Census
public import NashFacets.Necessity
public import NashFacets.Flexibility

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace SplitFive


open Filter
open scoped Topology

def seven (f : System I ℝ) :=
  count inside f = 44 ∧ (∀ i : I, ∀ b, count (facet i b) f =
    if i = 0 ∨ i = 2 ∨ i = 4 then 9 else 0) ∧ total {0,2,4} f = 98

theorem seven_counts {f : System I ℝ} (h : ∀ s, count s f = Cert.expected s) : seven f := by
  refine ⟨(h inside).trans (by decide),fun i b => (h _).trans ?_,?_⟩
  · fin_cases i <;> cases b <;> decide
  · simp only [total,sides,h]
    decide +kernel

/-- Exact counts on all 243 supports for the displayed rational game.
The entire table persists in the full space of games. -/
theorem attainment :
    let u := tabulate specified
    RationalGame u ∧ rows u = specified ∧ rows u = exampleFactors.game ∧
    AllRegular (rows u) ∧ seven (rows u) ∧
    (∀ s, count s (rows u) = Cert.expected s) ∧
    Cert.totals (fun s => count s (rows u)) ∧
    ∀ᶠ v in 𝓝 u, AllRegular (rows v) ∧ seven (rows v) ∧
      ∀ s, count s (rows v) = count s (rows u) := by
  let u := tabulate specified
  have he : rows u = specified := tabulate_rows fit
  have hr : AllRegular (rows u) := by
    rw [he]
    exact fun s => (Cert.recorded s).1
  have hc (s) : count s (rows u) = Cert.expected s := by
    rw [he]
    exact (Cert.recorded s).2
  refine ⟨Cert.rational,he,he.trans factored.symm,hr,seven_counts hc,hc,?_,?_⟩
  · change Cert.totals (fun s => count s (rows u))
    rw [funext hc]
    exact Cert.measured
  filter_upwards [stable_table hr] with v hv
  exact ⟨hv.1,seven_counts (fun s => (hv.2 s).trans (hc s)),hv.2⟩

end SplitFive

end NashFacets
