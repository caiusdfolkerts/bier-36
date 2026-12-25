module

public import SmallBier.Example
public import SmallBier.Support
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Pi

/-!
# Homogeneous coordinates

A supporting hyperplane of an affine realization gives a linear functional
on homogeneous coordinates that vanishes exactly on the given face.
-/

@[expose] public section

namespace SmallBier

/-- Lift a realization in $\mathbb R^{17}$ to homogeneous coordinates indexed by the
eighteen labels. -/
theorem supports_of_realization
    (h : ∃ v : E ⊕ E → Fin 17 → ℝ, ∀ s ∈ bier,
      ∃ (l : (Fin 17 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ i, if i ∈ s then l (v i) = c else c < l (v i)) :
    ∃ x p, Supports K x p := by
  obtain ⟨v, hv⟩ := h
  let e : Option (Fin 17) ≃ E := Fintype.equivOfCardEq (by simp)
  let lift (y : Fin 17 → ℝ) (i : E) : ℝ := (e.symm i).elim 1 y
  refine ⟨fun i ↦ lift (v (.inl i)), fun i ↦ lift (v (.inr i)), ?_⟩
  intro A B hA hB hd
  have hs : A.disjSum B ∈ bier := by
    simp only [bier, Set.mem_ofPred_eq, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    exact ⟨hA, hB, hd⟩
  obtain ⟨l, c, hl⟩ := hv _ hs
  let π : (E → ℝ) →ₗ[ℝ] (Fin 17 → ℝ) :=
    LinearMap.pi fun i ↦ LinearMap.proj (φ := fun _ : E ↦ ℝ) (e (some i))
  let L : (E → ℝ) →ₗ[ℝ] ℝ := l.comp π - c • LinearMap.proj (φ := fun _ : E ↦ ℝ) (e none)
  have hL (y : Fin 17 → ℝ) : L (lift y) = l y - c := by
    change l (fun i ↦ lift y (e (some i))) - c * lift y (e none) = l y - c
    simp [lift]
  refine ⟨L, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa only [hL, sub_eq_zero, sub_pos, Finset.inl_mem_disjSum] using hl (.inl i)
  · simpa only [hL, sub_eq_zero, sub_pos, Finset.inr_mem_disjSum] using hl (.inr i)

end SmallBier
