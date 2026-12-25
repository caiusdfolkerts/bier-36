module

public import SmallBier.Example
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# From a boundary face poset to a supporting functional for each face

Choose a point in the exposed face corresponding to each singleton. If that
point lies in a second face, the two faces have nonempty intersection. Its
preimage is a nonempty subset of the singleton, so the singleton belongs to
the second face. This recovers the exact vertex incidences.
-/

@[expose] public section

namespace SmallBier

abbrev BoundaryFaces (P : Set (Fin 17 → ℝ)) :=
  {F : Set (Fin 17 → ℝ) // IsExposed ℝ P F ∧ F.Nonempty ∧ F ≠ P}

theorem support_of_orderIso (P : Set (Fin 17 → ℝ))
    (e : {s : Finset (E ⊕ E) // s ∈ bier ∧ s.Nonempty} ≃o BoundaryFaces P) :
    ∃ v : E ⊕ E → Fin 17 → ℝ, ∀ s ∈ bier,
      ∃ (l : (Fin 17 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ i, if i ∈ s then l (v i) = c else c < l (v i) := by
  let atom : E ⊕ E → {s : Finset (E ⊕ E) // s ∈ bier ∧ s.Nonempty} :=
    fun i ↦ ⟨{i}, singleton_mem_bier i, Finset.singleton_nonempty i⟩
  choose v hv using fun i ↦ (e (atom i)).property.2.1
  have hvP (i) : v i ∈ P := (e (atom i)).property.1.subset (hv i)
  refine ⟨v, ?_⟩
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact ⟨0, -1, by simp⟩
  let S := (⟨s, hs, hn⟩ : {s : Finset (E ⊕ E) // s ∈ bier ∧ s.Nonempty})
  have hinc (i) : v i ∈ (e S).val ↔ i ∈ s := by
    constructor
    · intro hi
      have hproper : (e (atom i)).val ∩ (e S).val ≠ P := by
        intro heq
        apply (e S).property.2.2
        apply (e S).property.1.subset.antisymm
        exact le_trans heq.symm.le Set.inter_subset_right
      let F : BoundaryFaces P :=
        ⟨(e (atom i)).val ∩ (e S).val, (e (atom i)).property.1.inter (e S).property.1,
          ⟨v i, hv i, hi⟩, hproper⟩
      have h₁ : e.symm F ≤ atom i := e.symm_apply_le.mpr (show F ≤ e (atom i) from
        Set.inter_subset_left)
      have h₂ : e.symm F ≤ S := e.symm_apply_le.mpr (show F ≤ e S from Set.inter_subset_right)
      obtain ⟨j, hj⟩ := (e.symm F).property.2
      have he : j = i := Finset.mem_singleton.mp (show j ∈ (atom i).val from h₁ hj)
      exact he ▸ (show j ∈ s from h₂ hj)
    · intro hi
      have hle : atom i ≤ S := Finset.singleton_subset_iff.mpr hi
      exact e.monotone hle (hv i)
  obtain ⟨l, hl⟩ := (e S).property.1 (e S).property.2.1
  obtain ⟨w, hw⟩ := (e S).property.2.1
  rw [hl] at hw
  refine ⟨-l.toLinearMap, -l w, ?_⟩
  intro i
  have hvw := hw.2 (v i) (hvP i)
  split
  · next hi =>
      have hx := (hinc i).mpr hi
      rw [hl] at hx
      exact congrArg Neg.neg (hvw.antisymm (hx.2 w hw.1))
  · next hi =>
      apply neg_lt_neg
      refine hvw.lt_of_ne fun heq ↦ hi ((hinc i).mp ?_)
      rw [hl]
      exact ⟨hvP i, fun y hy ↦ (hw.2 y hy).trans_eq heq.symm⟩

end SmallBier
