module

public import NashFacets.Catalogue

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}

open SplitFive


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

def layer (c : Mask → ℕ) (k : ℕ) := ∑ s : Mask, if (mixers s).card = k then c s else 0

def totals (c : Mask → ℕ) : Prop :=
  ∑ s, c s = 125 ∧ ∀ k : Fin 6, layer c k = ![2,0,5,20,54,44] k

theorem measured : totals expected := by
  unfold totals
  decide +kernel

theorem ternary {P : Option Bool → Prop} (hn : P none) (ha : P (some false))
    (hb : P (some true)) : ∀ v, P v := by
  rintro (_|(_|_))
  · exact hn
  · exact ha
  · exact hb

end Cert

end NashFacets
