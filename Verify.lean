module

public import SmallBier
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Checking the Formal Conjectures statement

The definitions below come from [BierSpheres.lean](https://github.com/google-deepmind/formal-conjectures/pull/11880)
with the problem metadata omitted. We relabel the two planes by `Fin 18` and identify
the two face posets before applying `SmallBier.bier36`.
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

theorem inl_mem_vertices (i : Fin (d + 2)) :
    Sum.inl i ∈ K.vertices ↔ {i} ∈ K.faces := by
  constructor
  · exact fun h ↦ h.2.1
  · intro hi
    have hdual : (∅ : Finset (Fin (d + 2)))ᶜ ∉ K.faces := by simpa using K.proper
    exact ⟨Finset.singleton_nonempty _, hi, hdual, disjoint_bot_right⟩

theorem inr_mem_vertices (i : Fin (d + 2)) :
    Sum.inr i ∈ K.vertices ↔ {i}ᶜ ∉ K.faces := by
  constructor
  · exact fun h ↦ h.2.2.1
  · exact fun hi ↦ ⟨Finset.singleton_nonempty _, K.empty_mem, hi, disjoint_bot_left⟩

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

open SmallBier

noncomputable section

def labels : Fin 18 ≃ E := Fintype.equivOfCardEq (by simp)

def pairLabels := labels.sumCongr labels

def planes : Input 16 where
  faces := {s | K (s.map labels.toEmbedding)}
  empty_mem := K_of_card_lt (by simp)
  downward := by
    intro s t h ht
    exact K_downward (Finset.map_subset_map.mpr h) ht
  proper := not_K_of_card_gt (by simp)

theorem transport (s : Finset (Fin 18 ⊕ Fin 18)) :
    s ∈ planes.bier.faces ↔
      s.map pairLabels.toEmbedding ∈ bier ∧ (s.map pairLabels.toEmbedding).Nonempty := by
  have hl : (s.map pairLabels.toEmbedding).toLeft = s.toLeft.map labels.toEmbedding := by
    ext i
    simp [Finset.mem_map_equiv, pairLabels]
  have hr : (s.map pairLabels.toEmbedding).toRight = s.toRight.map labels.toEmbedding := by
    ext i
    simp [Finset.mem_map_equiv, pairLabels]
  have hc : (s.toRight.map labels.toEmbedding)ᶜ = s.toRightᶜ.map labels.toEmbedding := by
    ext i
    simp [Finset.mem_map_equiv]
  simp only [planes, Input.bier, bier, Set.mem_ofPred_eq, hl, hr, hc,
    Finset.disjoint_map, Finset.map_nonempty]
  exact and_comm

def facesIso : planes.bier.faces ≃o
    {s : Finset (E ⊕ E) // s ∈ bier ∧ s.Nonempty} where
  toFun s := ⟨s.val.map pairLabels.toEmbedding, (transport _).mp s.property⟩
  invFun t := ⟨t.val.map pairLabels.symm.toEmbedding, (transport _).mpr (by
    have h : (t.val.map pairLabels.symm.toEmbedding).map pairLabels.toEmbedding = t.val := by
      ext; simp [Finset.mem_map_equiv]
    rw [h]
    exact t.property)⟩
  left_inv s := by
    apply Subtype.ext
    change (s.val.map pairLabels.toEmbedding).map pairLabels.symm.toEmbedding = s.val
    ext; simp [Finset.mem_map_equiv]
  right_inv t := by
    apply Subtype.ext
    change (t.val.map pairLabels.symm.toEmbedding).map pairLabels.toEmbedding = t.val
    ext; simp [Finset.mem_map_equiv]
  map_rel_iff' := by
    intro a b
    exact Finset.map_subset_map

theorem minimum_dimension.variants.folkerts :
    ∃ K : Input 16, ¬ K.IsPolytopal ∧ K.vertices.ncard = 36 := by
  refine ⟨planes, ?_, ?_⟩
  · rintro ⟨V, _, ⟨e⟩⟩
    exact bier36.2.2 (convexHull ℝ (V : Set (Fin 17 → ℝ))) ⟨facesIso.symm.trans e⟩
  · have h : planes.vertices = Set.univ := by
      apply Set.eq_univ_of_forall
      intro i
      apply (transport {i}).mpr
      rw [Finset.map_singleton]
      exact ⟨singleton_mem_bier _, Finset.singleton_nonempty _⟩
    rw [h]
    simp [Nat.card_eq_fintype_card, Fintype.card_sum]

end
end BierSpheres

/-- info: 'BierSpheres.minimum_dimension.variants.folkerts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BierSpheres.minimum_dimension.variants.folkerts
