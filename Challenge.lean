/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Pi

/-!
# A nonpolytopal Bier sphere from two affine planes

Ferents and Limonchenko ask for the smallest dimension and the fewest
vertices of a nonpolytopal Bier sphere (arXiv:2612.02875, Problem 2.8).
The example below gives upper bounds of 16 and 36 respectively.
Neither minimality assertion is part of the theorem.

The dimension convention is that the Bier construction on 18 labels
gives a sphere of dimension 16. The two copies of each label are counted
separately when both occur as vertices. Polytopality here means that
the nonempty faces, ordered by inclusion, form the boundary face poset
of a full-dimensional convex polytope in real 17-space.
-/

@[expose] public section

namespace BierSpheres

/-- A nonempty proper simplicial complex on $d + 2$ labels gives a Bier sphere
of dimension $d$. A label whose singleton is absent is called a ghost. -/
structure Input (d : ℕ) where
  faces : Set (Finset (Fin (d + 2)))
  empty_mem : ∅ ∈ faces
  downward : IsLowerSet faces
  proper : Finset.univ ∉ faces

namespace Input

variable {d : ℕ} (K : Input d)

/-- The deleted join of $K$ and its Alexander dual. The two copies of the labels
are unprimed and primed, respectively. Mathlib omits the empty face. -/
def bier : PreAbstractSimplicialComplex (Fin (d + 2) ⊕ Fin (d + 2)) where
  faces := {s | s.Nonempty ∧ s.toLeft ∈ K.faces ∧ s.toRightᶜ ∉ K.faces ∧
    Disjoint s.toLeft s.toRight}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hL, hR, hdisj⟩
    refine ⟨hs, fun t hts ht ↦ ?_⟩
    have hleft := Finset.toLeft_subset_toLeft hts
    have hright := Finset.toRight_subset_toRight hts
    exact ⟨ht, K.downward hleft hL,
      fun h ↦ hR (K.downward (Finset.compl_subset_compl.mpr hright) h),
      hdisj.mono hleft hright⟩

/-- Only singleton faces count as vertices of the sphere. -/
def vertices : Set (Fin (d + 2) ⊕ Fin (d + 2)) :=
  {v | {v} ∈ K.bier.faces}

/-- The nonempty proper faces of a polytope, ordered by inclusion. -/
abbrev BoundaryFaces (P : Set (Fin (d + 1) → ℝ)) :=
  {F : Set (Fin (d + 1) → ℝ) // IsExposed ℝ P F ∧ F.Nonempty ∧ F ≠ P}

/-- The Bier sphere is polytopal if its face poset is isomorphic to the boundary
face poset of a convex $(d + 1)$-polytope. This forces the polytope to be simplicial. -/
def IsPolytopal : Prop :=
  ∃ V : Finset (Fin (d + 1) → ℝ),
    let P := convexHull ℝ (V : Set (Fin (d + 1) → ℝ))
    affineSpan ℝ P = ⊤ ∧ Nonempty (K.bier.faces ≃o BoundaryFaces P)

end Input

/-- There is a nonpolytopal Bier 16-sphere with 36 vertices. -/
theorem minimum_dimension.variants.folkerts :
    ∃ K : Input 16, ¬ K.IsPolytopal ∧ K.vertices.ncard = 36 := by
  sorry

end BierSpheres
