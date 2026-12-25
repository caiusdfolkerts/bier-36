module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Supporting hyperplanes and signs of row replacements

We work in homogeneous coordinates. A support for a face vanishes on its
vertices and is strictly positive on every other vertex.
-/

@[expose] public section

namespace SmallBier
noncomputable section
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A transversal takes the negative of each selected unprimed row. -/
def frame (x p : ι → ι → ℝ) (A : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i ↦ if i ∈ A then -x i else p i

/-- Every face of the deleted join admits a strict supporting functional. -/
def Supports (K : Finset ι → Prop) (x p : ι → ι → ℝ) : Prop :=
  ∀ A B : Finset ι, K A → ¬ K Bᶜ → Disjoint A B →
    ∃ l : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ i, if i ∈ A then l (x i) = 0 else 0 < l (x i)) ∧
      (∀ i, if i ∈ B then l (p i) = 0 else 0 < l (p i))

omit [Fintype ι] in
@[simp] theorem frame_apply (x p : ι → ι → ℝ) (A : Finset ι) (i : ι) :
    frame x p A i = if i ∈ A then -x i else p i := rfl

omit [DecidableEq ι] in
private theorem coeff_zero {R : Matrix ι ι ℝ} {c : ι → ℝ}
    (hc : ∑ i, c i • R i = 0) (k : ι) (l : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hk : l (R k) ≠ 0) (h : ∀ i, i ≠ k → c i = 0 ∨ l (R i) = 0) : c k = 0 := by
  have he := congrArg l hc
  rw [map_sum, Finset.sum_eq_single k, map_zero, map_smul, smul_eq_mul] at he
  · exact (mul_eq_zero.mp he).resolve_right hk
  · intro i _ hi
    rw [map_smul, smul_eq_mul]
    exact mul_eq_zero.mpr (h i hi)
  · simp

/-- The strict sign of a replacement agrees with the side of the facet
on which the replacement lies. -/
theorem replacement_pos (R : Matrix ι ι ℝ) (j : ι)
    (l : (ι → ℝ) →ₗ[ℝ] ℝ) (hj : 0 < l (R j))
    (hz : ∀ i, i ≠ j → l (R i) = 0)
    (hsep : ∀ k, k ≠ j → ∃ g : (ι → ℝ) →ₗ[ℝ] ℝ, g (R k) ≠ 0 ∧
      ∀ i, i ≠ j → i ≠ k → g (R i) = 0)
    (v : ι → ℝ) (hv : 0 < l v) :
    0 < R.det * (R.updateRow j v).det := by
  have hi : LinearIndependent ℝ R.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hcj := coeff_zero (R := R) hc j l hj.ne' (fun i h ↦ .inr (hz i h))
    by_cases he : k = j
    · exact he ▸ hcj
    obtain ⟨g, hg, hg'⟩ := hsep k he
    exact coeff_zero (R := R) hc k g hg fun i hik ↦ by
      by_cases hij : i = j
      · exact .inl (hij.symm ▸ hcj)
      · exact .inr (hg' i hij hik)
  have hd : R.det ≠ 0 :=
    (R.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_row_iff_isUnit.mp hi)).ne_zero
  let : Nonempty ι := ⟨j⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  let c := b.repr v
  have he : ∑ i, c i • R i = v := by
    have hb (i : ι) : b i = R i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi (by simp)) i
    simpa only [hb] using b.sum_repr v
  have hl := congrArg l he
  rw [map_sum, Finset.sum_eq_single j, map_smul, smul_eq_mul] at hl
  · have hc : 0 < c j := pos_of_mul_pos_left (hl.symm ▸ hv) hj.le
    rw [← he, Matrix.det_updateRow_sum, smul_eq_mul, mul_left_comm]
    exact mul_pos hc (mul_self_pos.mpr hd)
  · intro i _ hij
    simp [hz i hij]
  · simp

variable {K : Finset ι → Prop} {x p : ι → ι → ℝ}

/-- Strict support along a crossing of the boundary of the order ideal. -/
theorem crossing (hK : ∀ {s t}, s ⊆ t → K t → K s) (h : Supports K x p)
    (A : Finset ι) (j : ι) (hj : j ∉ A) (ha : K A) (hb : ¬ K (insert j A)) :
    (∀ k ∉ A, (frame x p A).det * ((frame x p A).updateRow j (-x k)).det < 0) ∧
    (∀ k ∈ A, 0 < (frame x p A).det * ((frame x p A).updateRow j (p k)).det) := by
  let B := (insert j A)ᶜ
  have hd : Disjoint A B := by simp [B, Finset.disjoint_left]; grind
  have hB : ¬ K Bᶜ := by simpa [B]
  obtain ⟨l, hl, hl'⟩ := h A B ha hB hd
  have hpos : 0 < l (frame x p A j) := by simpa [hj, B] using hl' j
  have hz : ∀ i, i ≠ j → l (frame x p A i) = 0 := by
    intro i hi
    by_cases hia : i ∈ A
    · simpa [hia] using hl i
    · simpa [hia, B, hi] using hl' i
  have hsep : ∀ k, k ≠ j → ∃ g : (ι → ℝ) →ₗ[ℝ] ℝ, g (frame x p A k) ≠ 0 ∧
      ∀ i, i ≠ j → i ≠ k → g (frame x p A i) = 0 := by
    intro k hk
    obtain ⟨g, gx, gp⟩ := h (A.erase k) (B.erase k) (hK (Finset.erase_subset _ _) ha)
      (fun h' ↦ hB (hK (Finset.compl_subset_compl.mpr (Finset.erase_subset _ _)) h'))
      (hd.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    refine ⟨g, ?_, ?_⟩
    · by_cases hka : k ∈ A
      · have h' : 0 < g (x k) := by simpa using gx k
        simpa [hka] using h'.ne'
      · have h' : 0 < g (p k) := by simpa using gp k
        simpa [hka] using h'.ne'
    · intro i hij hik
      by_cases hia : i ∈ A
      · simpa [hia, hik] using gx i
      · simpa [hia, B, hij, hik] using gp i
  have hp := replacement_pos (frame x p A) j l hpos hz hsep
  constructor
  · intro k hk
    have ht := hp (x k) (by simpa [hk] using hl k)
    rw [← neg_one_smul ℝ (x k), det_updateRow_smul, neg_one_mul, mul_neg]
    exact neg_neg_of_pos ht
  · intro k hk
    exact hp (p k) (by simpa [B, hk] using hl' k)

end
end SmallBier
