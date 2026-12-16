module

public import NashFacets

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Filter
open scoped Topology Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem four_facets {i j : ι} (hne : i ≠ j) (hm : 4 ≤ Fintype.card ι) :
    ∃ u : Game ι, RationalGame u ∧ Switch.Four i j (rows u) ∧
      (∀ r, r ≠ i → r ≠ j → ProductRow r (rows u r)) ∧
      ∀ᶠ v in 𝓝 u, Switch.Four i j (rows v) := by
  obtain ⟨u,hu,hmx,hr,ho⟩ := Switch.four_maxima hne hm
  refine ⟨u,hu,hmx,?_,ho⟩
  intro r hi hj
  rw [hr r hi hj]
  exact Ordinary.thresholds_product _ _

/- Public formulas for the exact statement, definitionally equal to the internal
coefficients and census used by the proof. -/
namespace Exhibit
open SplitFive (I)
open Cert (Mask)
def G (j u v : ℝ) := v - 1/4 - u/2 - j/100*(u-1/3)*(v-7/12) - j^2/100000
def L (i : I) (p : I → ℝ) : ℝ :=
  ![p 1 - 1/3, p 0 - 11/67, G 1 (p 0) (p 1), G 2 (p 0) (p 1), G 3 (p 0) (p 1)] i
def R (i : I) (p : I → ℝ) : ℝ :=
  let X := (12*p 4 - 1)/10
  let T := 10*p 3 - 5
  let Y := p 2
  let A := (252*X+126)*T-379*X+58
  let B := (6426-5355*X)*T+1910*X-3192
  let N := (X+1)*T-2*X+2/9
  let F := (1-Y)*A + Y*B
  ![F,F+(Y-19/20)*N,T-X,(X-1/20)*(Y-3/5),Y-T] i
def specified (i : I) (p : I → ℝ) := L i p * R i p
def seven (f : System I ℝ) :=
  count inside f = 44 ∧ (∀ i : I, ∀ b, count (facet i b) f =
    if i = 0 ∨ i = 2 ∨ i = 4 then 9 else 0) ∧ total {0,2,4} f = 98
def expected (s : Mask) : ℕ :=
  match s 0, s 1, s 2, s 3, s 4 with
  | none, none, none, none, none => 44
  | none, none, none, none, some false => 9
  | none, none, none, none, some true => 9
  | none, none, some false, none, none => 9
  | none, none, some false, none, some false => 2
  | none, none, some false, none, some true => 2
  | none, none, some true, none, none => 9
  | none, none, some true, none, some false => 2
  | none, none, some true, none, some true => 2
  | none, none, some true, some true, some true => 1
  | some false, none, none, none, none => 9
  | some false, none, none, none, some false => 2
  | some false, none, none, none, some true => 2
  | some false, some false, some false, some true, some true => 1
  | some false, some true, none, none, none => 2
  | some false, some true, some false, some false, some true => 1
  | some true, none, none, none, none => 9
  | some true, none, none, none, some false => 2
  | some true, none, none, none, some true => 2
  | some true, some false, none, none, none => 2
  | some true, some false, none, none, some false => 1
  | some true, some false, none, none, some true => 1
  | some true, some true, some false, none, none => 1
  | some true, some true, some true, none, none => 1
  | _, _, _, _, _ => 0
end Exhibit

open Exhibit in
theorem rational_example :
    let u := tabulate specified
    RationalGame u ∧ rows u = specified ∧ (∃ g : Factors SplitFive.block, rows u = g.game) ∧
    AllRegular (rows u) ∧ seven (rows u) ∧
    (∀ s, count s (rows u) = expected s) ∧
    Cert.totals (fun s => count s (rows u)) ∧
    ∀ᶠ v in 𝓝 u, AllRegular (rows v) ∧ seven (rows v) ∧
      ∀ s, count s (rows v) = count s (rows u) := by
  obtain ⟨hr,hs,hg,h⟩ := SplitFive.attainment
  exact ⟨hr,hs,⟨SplitFive.exampleFactors,hg⟩,h⟩

namespace Exception
variable {f : System I ℝ} {x y : X}

theorem two_evaluations (hf : Along opp f) (hx : Regular inside f x) (hy : Regular inside f y)
    (hne : x ≠ y) (i : I) :
    ∃ j k : I, ∃ c d : V, ∃ E : V →ₗ[ℝ] ℝ × ℝ, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ x j ≠ y j ∧
      form j k c = f i ∧ (∀ v, E v = (form j k v x, form j k v y)) ∧
      Surjective E ∧ Module.finrank ℝ E.ker = 2 ∧
      (∀ᶠ t : ℝ in 𝓝 0, let g := vary f i j k (c + t • d)
        Along opp g ∧ Regular inside g x ∧ Regular inside g y ∧
          (t ≠ 0 → ¬∃ a : ℝ, ∀ z, g i z = a * f i z)) := by
  obtain ⟨j,k,c,d,hj,hk,hjk,hd,hf',h⟩ := flexibility hf hx hy hne i
  exact ⟨j,k,c,d,tests j k x y,hj,hk,hjk,hd,hf',fun _ => rfl,h⟩
end Exception
end NashFacets
