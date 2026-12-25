module

public import SmallBier.Average
public import SmallBier.Bridge
public import SmallBier.Realization
public import SmallBier.Test

/-!
# A nonpolytopal Bier sphere from two affine planes

The complex `K` on eighteen labels is defined in `SmallBier.Planes`.
Its Bier sphere `bier` is the deleted join with its Alexander dual.
We prove the stronger obstruction that no placement in real affine
17-space exposes every prescribed face, even if extra faces are allowed.
-/

@[expose] public section

namespace SmallBier

/-- Every face is cut out on the labelled points by a supporting hyperplane.
The empty face is allowed, with all points strictly on one side. -/
def HasSupportingHyperplanes : Prop :=
  ∃ v : E ⊕ E → Fin 17 → ℝ, ∀ s ∈ bier,
    ∃ (l : (Fin 17 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ i, if i ∈ s then l (v i) = c else c < l (v i)

/-- The supporting hyperplanes alone force two incompatible inequalities. -/
theorem no_supports : ¬ HasSupportingHyperplanes := by
  intro h
  obtain ⟨x, p, hs⟩ := supports_of_realization h
  exact SmallBier.contradiction _ (four_label_tests hs)

/-- The two affine planes give a nonpolytopal Bier 16-sphere on 36 vertices.
Dimension is one less than the maximum face cardinality. No subset of real
17-space, in particular no convex polytope, has the required boundary poset. -/
theorem bier36 :
    IsGreatest (Finset.card '' bier) 17 ∧
    {v : E ⊕ E | {v} ∈ bier}.ncard = 36 ∧
    ∀ P : Set (Fin 17 → ℝ),
      ¬ Nonempty ({s : Finset (E ⊕ E) // s ∈ bier ∧ s.Nonempty} ≃o BoundaryFaces P) := by
  refine ⟨bier_max_card, bier_vertex_count, ?_⟩
  rintro P ⟨e⟩
  exact no_supports (support_of_orderIso P e)

end SmallBier
