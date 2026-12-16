module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Filter
open scoped Topology Classical
section
variable {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

abbrev Profile (ι 𝕜 : Type) := ι → 𝕜
def Multi (f : Profile ι 𝕜 → 𝕜) : Prop :=
  ∀ x i, f x = (1-x i) * f (update x i 0) + x i * f (update x i 1)
def Fits (s : Finset ι) (f : Profile ι 𝕜 → 𝕜) : Prop :=
  Multi f ∧ ∀ i ∉ s, ∀ x v, f (update x i v) = f x
def slope (f : Profile ι 𝕜 → 𝕜) (x : Profile ι 𝕜) (j : ι) : 𝕜 :=
  f (update x j 1) - f (update x j 0)
abbrev System (ι 𝕜 : Type) := ι → Profile ι 𝕜 → 𝕜
def jac (f : System ι 𝕜) (x : Profile ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => slope (f i) x j
def Simple (f : System ι 𝕜) (x : Profile ι 𝕜) : Prop :=
  (∀ i, f i x = 0) ∧ Injective (jac f x).mulVec
def Along (s : ι → Finset ι) (f : System ι 𝕜) := ∀ i, Fits (s i) (f i)
abbrev Matchings (s : ι → Finset ι) := {σ : Equiv.Perm ι // ∀ i, σ i ∈ s i}
def capacity (s : ι → Finset ι) := Nat.card (Matchings s)
def opp (i : ι) := univ.erase i
variable {s : ι → Finset ι} {f : System ι 𝕜}

theorem capacity_bound {I : Type} [Finite I] (hf : Along s f) {p : I → Profile ι 𝕜}
    (hp : Injective p) (hr : ∀ a, Simple f (p a)) : Nat.card I ≤ capacity s := by sorry
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def mix (a b x : ℝ) := (1-x)*a + x*b
def affine (a : ℝ → ℝ) := ∀ x, a x = mix (a 0) (a 1) x
def payoff (p q r s y z : ℝ) := p + q*y + r*z + s*y*z
abbrev Game (ι : Type) := ι → (ι → Bool) → ℝ
def action (b : Bool) : ℝ := if b then 1 else 0
def mass (b : ι → Bool) (x : Profile ι ℝ) : ℝ :=
  ∏ j, if b j then x j else (1 - x j)
def rows (u : Game ι) : System ι ℝ := fun i x =>
  ∑ b : ι → Bool, (u i (update b i true) - u i (update b i false)) * mass b (update x i 0)
def tabulate (f : System ι ℝ) : Game ι :=
  fun i b => if b i then f i (action ∘ b) else 0
def RationalGame (u : Game ι) := ∀ i b, ∃ a : ℚ, (a : ℝ) = u i b
abbrev Face (ι : Type) := ι → Option Bool
def inside : Face ι := fun _ => none
def facet (i : ι) (b : Bool) : Face ι := fun j => if j = i then some b else none
def mixers (s : Face ι) := univ.filter fun i => s i = none
def allowed (s : Face ι) (i : ι) := if s i = none then opp i else {i}
def equations (s : Face ι) (f : System ι ℝ) : System ι ℝ :=
  fun i x => match s i with
  | none => f i x
  | some b => x i - action b
def test (a : Option Bool) (t d : ℝ) : Prop :=
  match a with
  | none => 0 < t ∧ t < 1
  | some false => d < 0
  | some true => 0 < d
def Regular (s : Face ι) (f : System ι ℝ) (x : Profile ι ℝ) : Prop :=
  Simple (equations s f) x ∧ ∀ i, test (s i) (x i) (f i x)
def Nash (s : Face ι) (f : System ι ℝ) (x : Profile ι ℝ) : Prop :=
  ∀ i, match s i with
  | none => 0 < x i ∧ x i < 1 ∧ f i x = 0
  | some false => x i = 0 ∧ f i x ≤ 0
  | some true => x i = 1 ∧ 0 ≤ f i x
def Attains (s : Face ι) (f : System ι ℝ) (n : ℕ) :=
  ∃ p : Fin n → Profile ι ℝ, Injective p ∧ ∀ a, Regular s f (p a)
def Full (s : Face ι) (f : System ι ℝ) := Attains s f (numDerangements (mixers s).card)
def count (s : Face ι) (f : System ι ℝ) := Nat.card {x // Regular s f x}
def sides (i : ι) (f : System ι ℝ) := count (facet i false) f + count (facet i true) f
def total (P : Finset ι) (f : System ι ℝ) :=
  count inside f + ∑ i ∈ P, sides i f
def AllRegular (f : System ι ℝ) := ∀ s x, Nash s f x → Regular s f x
def FullyMixed (f : System ι ℝ) (x : Profile ι ℝ) :=
  Simple f x ∧ ∀ i, 0 < x i ∧ x i < 1

theorem rows_fit (u : Game ι) : Along opp (rows u) := by sorry

theorem tabulate_rows {f : System ι ℝ} (hf : Along opp f) : rows (tabulate f) = f := by sorry
section
variable {s : Face ι} {f : System ι ℝ} {x : Profile ι ℝ}

theorem Regular.nash (h : Regular s f x) : Nash s f x := by sorry

theorem Attains.bound {k : ℕ} (h : Attains s f k) (hf : Along opp f) :
    k ≤ numDerangements (mixers s).card := by sorry

theorem regular_finite (hf : Along opp f) (s : Face ι) : Finite {x // Regular s f x} := by sorry

theorem Full.count_eq (h : Full s f) (hf : Along opp f) :
    count s f = numDerangements (mixers s).card := by sorry
end
section
variable {κ : Type} [DecidableEq κ]
def fiber (c : ι → κ) (b : κ) := univ.filter fun j => c j = b
end
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c a : ι → κ} {x : Profile ι ℝ} {s : Face ι}
structure Factors (c : ι → κ) where
  part : ι → κ → Profile ι ℝ → ℝ
  respects : ∀ i b, Fits ((fiber c b).erase i) (part i b)
namespace Factors
variable (g : Factors c)
def game : System ι ℝ := fun i x => ∏ b, g.part i b x
def selected (s : Face ι) (a : ι → κ) : System ι ℝ :=
  equations s (fun i => g.part i (a i))
def slots (c a : ι → κ) (s : Face ι) (i : ι) := allowed s i ∩ fiber c (a i)
def Compatible (c a : ι → κ) (s : Face ι) := ∀ i, s i ≠ none → a i = c i
def Single (c : ι → κ) (i : ι) := ∀ j, c j = c i → j = i
def Pair (c : ι → κ) (i k : ι) := i ≠ k ∧ ∀ j, c j = c i ↔ j = i ∨ j = k
def Paired (c : ι → κ) (P : Finset ι) (i : ι) := ∃ k ∈ P, Pair c i k
def SmallBlocks (c : ι → κ) := ∀ i, Single c i ∨ ∃ k, Pair c i k

theorem pair_bound (P : Finset ι) :
    total P g.game ≤ numDerangements (Fintype.card ι) +
      (2 * P.card - (P.filter (Single c)).card - (P.filter (Paired c P)).card) *
        numDerangements (Fintype.card ι - 1) := by sorry

theorem small_bound (hc : SmallBlocks c) :
    total univ g.game ≤ numDerangements (Fintype.card ι) +
      Fintype.card ι * numDerangements (Fintype.card ι - 1) := by sorry
variable {g}

theorem allocation_bound {I : Type} [Finite I] {p : I → Profile ι ℝ} (hp : Injective p)
    (ha : Compatible c a s) (hr : ∀ i, Simple (g.selected s a) (p i)) :
    Nat.card I ≤ capacity (slots c a s) := by sorry

theorem filled (h : Full s g.game) (_ha : Compatible c a s) :
    ∃ p : Matchings (slots c a s) → Profile ι ℝ, Injective p ∧
      ∀ i, Regular s g.game (p i) ∧ Simple (g.selected s a) (p i) := by sorry

theorem all_combinations (h : Full s g.game) (ha : Compatible c a s)
    (hn : Nonempty (Matchings (slots c a s))) (hx : ∀ i, g.selected s a i x = 0) :
    Regular s g.game x ∧ Simple (g.selected s a) x := by sorry
end Factors
end

theorem sharp_pairs {κ : Type} [Fintype κ] [DecidableEq κ] (c : ι → κ)
    (hc : Factors.SmallBlocks c) :
    ∃ u : Game ι, RationalGame u ∧ (∃ g : Factors c, rows u = g.game) ∧
      total univ (rows u) =
        numDerangements (Fintype.card ι) + Fintype.card ι * numDerangements (Fintype.card ι - 1) := by sorry

theorem five_sharp {κ : Type} [Fintype κ] [DecidableEq κ] (c : Fin 5 → κ)
    (hc : Factors.SmallBlocks c) :
    (∀ g : Factors c, total univ g.game ≤ 89) ∧
      ∃ u : Game (Fin 5), RationalGame u ∧ (∃ g : Factors c, rows u = g.game) ∧
        total univ (rows u) = 89 := by sorry

def ProductRow (i : ι) (f : Profile ι ℝ → ℝ) :=
  ∃ (b : ℝ) (a : ι → ℝ → ℝ), (∀ j ∈ opp i, affine (a j)) ∧
    ∀ x, f x = b * ∏ j ∈ opp i, a j (x j)
def Except (q : ι) (f : System ι ℝ) := ∀ i, i ≠ q → ProductRow i (f i)
namespace Switch
def Four (i j : ι) (f : System ι ℝ) :=
  Full inside f ∧ (∀ b, Full (facet i b) f) ∧ (∀ b, Full (facet j b) f)
end Switch
namespace Ordinary
variable {q i k : ι} {f : System ι ℝ}

theorem one_row_bound (hp : Except q f) (hf : Along opp f) (P : Finset ι) :
    total P f + 2 * (P.erase q).card.choose 2 * numDerangements (Fintype.card ι - 3) ≤
      numDerangements (Fintype.card ι) +
        (2 * P.card - (if q ∈ P then 1 else 0)) * numDerangements (Fintype.card ι - 1) := by sorry

theorem five_loss {q i k : Fin 5} {f : System (Fin 5) ℝ} (hi : i ≠ k)
    (hp : Except q f) (hf : Along opp f) : total {i,k} f ≤ 78 := by sorry

theorem two_special (hi : i ≠ k) (hm : 5 ≤ Fintype.card ι)
    (hf : Along opp f) (h : Switch.Four i k f) :
    ∃ a b, a ≠ b ∧ ¬ ProductRow a (f a) ∧ ¬ ProductRow b (f b) := by sorry
end Ordinary

theorem four_facets {i j : ι} (hne : i ≠ j) (hm : 4 ≤ Fintype.card ι) :
    ∃ u : Game ι, RationalGame u ∧ Switch.Four i j (rows u) ∧
      (∀ r, r ≠ i → r ≠ j → ProductRow r (rows u r)) ∧
      ∀ᶠ v in 𝓝 u, Switch.Four i j (rows v) := by sorry
namespace Trio

theorem cube_faces {F : System (Fin 3) ℝ} (hf : Along opp F)
    (h : Full inside F) :
    let a := sides 0 F
    let d := sides 1 F
    let e := sides 2 F
    a+d+e ≤ 4 ∧ (a+d+e = 4 →
      (a=2 ∧ d=2 ∧ e=0) ∨ (a=2 ∧ d=0 ∧ e=2) ∨ (a=0 ∧ d=2 ∧ e=2)) := by sorry
end Trio

def tally (P : Bool → Prop) : ℕ := (if P false then 1 else 0) + (if P true then 1 else 0)
namespace Cert
abbrev I := Fin 5
abbrev Mask := Face I
def layer (c : Mask → ℕ) (k : ℕ) := ∑ s : Mask, if (mixers s).card = k then c s else 0
def totals (c : Mask → ℕ) : Prop :=
  ∑ s, c s = 125 ∧ ∀ k : Fin 6, layer c k = ![2,0,5,20,54,44] k
end Cert

namespace SplitFive
abbrev I := Fin 5
def block (i : I) : Bool := decide (2 ≤ i.val)
def fullSides (f : System I ℝ) (i : I) := tally fun b => Full (facet i b) f
variable {g : Factors block}

theorem six (h : Full inside g.game) : ∑ i, fullSides g.game i ≤ 6 := by sorry
end SplitFive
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
      ∀ s, count s (rows v) = count s (rows u) := by sorry

theorem payoff_recovery {I : Type} [Fintype I] (hm : 4 ≤ Fintype.card ι)
    {f : System ι ℝ} (hf : Along opp f) {x : I → Profile ι ℝ}
    (hc : Fintype.card I = numDerangements (Fintype.card ι)) (hx : Injective x)
    (hr : ∀ a, FullyMixed f (x a)) (i : ι) (g : Profile ι ℝ → ℝ) (hg : Fits (opp i) g)
    (hz : ∀ a, g (x a) = 0) : ∃! c : ℝ, ∀ y, g y = c * f i y := by sorry

theorem same_rows {I : Type} [Fintype I] (hm : 4 ≤ Fintype.card ι)
    {f g : System ι ℝ} (hf : Along opp f) (hg : Along opp g) {x : I → Profile ι ℝ}
    (hc : Fintype.card I = numDerangements (Fintype.card ι)) (hx : Injective x)
    (hr : ∀ a, FullyMixed f (x a)) (hs : ∀ a, FullyMixed g (x a)) :
    ∀ i, ∃ c : ℝ, c ≠ 0 ∧ ∀ y, g i y = c * f i y := by sorry

namespace Exception
abbrev V := Fin 4 → ℝ
abbrev I := Fin 3
abbrev X := Profile I ℝ
def form (j k : I) (c : V) (x : X) := payoff (c 0) (c 1) (c 2) (c 3) (x j) (x k)
def vary (f : System I ℝ) (i j k : I) (v : V) := update f i (form j k v)
variable {f : System I ℝ} {x y : X}

theorem two_evaluations (hf : Along opp f) (hx : Regular inside f x) (hy : Regular inside f y)
    (hne : x ≠ y) (i : I) :
    ∃ j k : I, ∃ c d : V, ∃ E : V →ₗ[ℝ] ℝ × ℝ, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ x j ≠ y j ∧
      form j k c = f i ∧ (∀ v, E v = (form j k v x, form j k v y)) ∧
      Surjective E ∧ Module.finrank ℝ E.ker = 2 ∧
      (∀ᶠ t : ℝ in 𝓝 0, let g := vary f i j k (c + t • d)
        Along opp g ∧ Regular inside g x ∧ Regular inside g y ∧
          (t ≠ 0 → ¬∃ a : ℝ, ∀ z, g i z = a * f i z)) := by sorry
end Exception
end NashFacets
