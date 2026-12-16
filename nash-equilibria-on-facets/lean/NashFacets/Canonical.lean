module

public import NashFacets.Tower

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function

namespace Cube

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]


def fill (s : Finset ι) (v : Mask ι) : Mask ι :=
  fun j => if j ∈ s then false else v j

def canonical {V : Type} (a : Table ι V) : Table ι V := fun s v => a s (fill s v)

omit [Fintype ι] in
theorem fill_same {s : Finset ι} {i : ι} (hi : i ∈ s) (v : Mask ι) (b : Bool) :
    fill s (update v i b) = fill s v := by
  funext j
  by_cases h : j = i
  · subst j; simp [fill,hi]
  · simp [fill,h]

omit [Fintype ι] in
theorem fill_erase {s : Finset ι} {i : ι} (_hi : i ∈ s) (v : Mask ι) (b : Bool) :
    fill (s.erase i) (update v i b) = update (fill s v) i b := by
  funext j
  by_cases h : j = i
  · subst j; simp [fill]
  · simp [fill,h]

variable {p : ι → R} {d : Axes ι R} {r : Chain ι R} {a : Family ι R}

theorem delta_canonical (d : Axes ι R) (a : Family ι R) :
    delta d (canonical a) = canonical (delta d a) := by
  funext s v
  refine sum_congr rfl fun i hi => ?_
  simp only [edge,canonical,fill_erase hi]

def Represents (p : ι → R) (d : Axes ι R) (r : Chain ι R) (a : Family ι R) :=
  ∀ s v, Coherent p d r a s v

theorem Represents.canonical' (h : Represents p d r a) :
    Represents p d r (canonical a) := by
  intro s v
  have he : aug d r s (fill s v) = aug d r s v := by
    by_cases hs : s = ∅
    · subst s; rw [show fill ∅ v = v by ext; simp [fill]]
    · simp [aug,hs]
  unfold Coherent
  rw [delta_canonical,canonical,canonical]
  exact (h s (fill s v)).trans (by rw [he])

def vertical (p : ι → R) (a : Family ι R) : Family ι R :=
  fun s v => bd p (a s v)

def correct (p : ι → R) (d : Axes ι R) (a b : Family ι R) :=
  a - delta d b - vertical p b

theorem Represents.correct' (h : Represents p d r a) (b : Family ι R) :
    Represents p d r (correct p d a b) := by
  intro s v
  simp only [correct,Coherent,delta_sub,delta_delta,Pi.sub_apply,sub_zero]
  have hh : bd p (a s v) = _ := h s v
  rw [bd_sub,bd_sub,vertical,bd_bd,sub_zero,hh,delta_bd]
  abel

end Cube

end NashFacets
