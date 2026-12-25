module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import SmallBier.Swap

/-!
# Row replacements and principal minors

All matrices in this file use rows for the homogeneous coordinates. The
coordinates of the replacement rows are stored in columns of the small matrix.
-/

@[expose] public section

namespace SmallBier

open Matrix

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Outside the selected rows, the matrix is the identity. Thus its determinant
reduces to the principal minor on those rows. -/
private theorem det_reduce {I : Type*} [Fintype I] [DecidableEq I] (r : I ↪ E)
    (P : Matrix E E ℝ) (hout : ∀ k, (∀ i, k ≠ r i) → P k = (1 : Matrix E E ℝ) k) :
    P.det = (P.submatrix r r).det := by
  let U : Matrix E I ℝ := of fun k i ↦ if k = r i then 1 else 0
  let V := (P - 1).submatrix r id
  have h₁ : 1 + U * V = P := by
    ext k l
    by_cases h : ∃ i, k = r i
    · obtain ⟨i, rfl⟩ := h
      simp [U, V, Matrix.mul_apply, r.injective.eq_iff, ite_mul]
    · push Not at h
      simp [U, V, Matrix.mul_apply, h, hout k h]
  have h₂ : 1 + V * U = P.submatrix r r := by
    ext i j
    simp [U, V, Matrix.mul_apply, mul_ite, Matrix.one_apply, r.injective.eq_iff]
  exact (congrArg det h₁).symm.trans ((det_one_add_mul_comm U V).trans (congrArg det h₂))

private theorem det_rows {I : Type*} [Fintype I] [DecidableEq I]
    (R : Matrix E E ℝ) (r : I ↪ E) (X : I → E → ℝ) (h : R.det ≠ 0)
    (M : Matrix E E ℝ) (hin : ∀ i, M (r i) = X i)
    (hout : ∀ k, (∀ i, k ≠ r i) → M k = R k) :
    M.det = R.det * (of fun i j ↦ (X j ᵥ* R⁻¹) (r i)).det := by
  have hu := isUnit_iff_ne_zero.mpr h
  have hp : ∀ k, (∀ i, k ≠ r i) → (M * R⁻¹) k = (1 : Matrix E E ℝ) k := by
    intro k hk
    rw [Matrix.mul_apply_eq_vecMul, hout k hk, ← Matrix.mul_apply_eq_vecMul,
      Matrix.mul_nonsing_inv R hu]
  have hM : ((M * R⁻¹).submatrix r r)ᵀ =
      of (fun i j ↦ (X j ᵥ* R⁻¹) (r i)) := by
    ext i j
    simp only [transpose_apply, submatrix_apply, Matrix.mul_apply_eq_vecMul, hin, of_apply]
  rw [← hM, det_transpose, ← det_reduce r _ hp, mul_comm R.det, ← det_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul R hu, Matrix.mul_one]

private theorem one_row (R : Matrix E E ℝ) (h : R.det ≠ 0)
    (i : E) (x : E → ℝ) :
    (R.updateRow i x).det = R.det * (x ᵥ* R⁻¹) i := by
  let r : Unit ↪ E := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hd := det_rows R r (fun _ ↦ x) h (R.updateRow i x)
    (fun _ ↦ updateRow_self) (fun _ hk ↦ updateRow_ne (hk ()))
  rw [det_unique (n := Unit)] at hd
  exact hd

private theorem two_rows (R : Matrix E E ℝ) (h : R.det ≠ 0)
    (i j : E) (x y : E → ℝ) (hij : i ≠ j) :
    ((R.updateRow i x).updateRow j y).det = R.det *
      ((x ᵥ* R⁻¹) i * (y ᵥ* R⁻¹) j - (y ᵥ* R⁻¹) i * (x ᵥ* R⁻¹) j) := by
  let r : Fin 2 ↪ E := ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hij]⟩
  have hd := det_rows R r ![x, y] h ((R.updateRow i x).updateRow j y)
    (by
      intro a
      fin_cases a
      · change (R.updateRow i x).updateRow j y i = x
        rw [updateRow_ne hij, updateRow_self]
      · exact updateRow_self)
    (fun _ hk ↦ (updateRow_ne (hk 1)).trans (updateRow_ne (hk 0)))
  rw [det_fin_two] at hd
  exact hd

variable (R : Matrix E E ℝ) (r : Fin 4 ↪ E) (X : Fin 4 → E → ℝ)

/-- Entry $(i,j)$ is the coordinate of the replacement row $X_j$ at slot $r_i$
in the original row basis. -/
def coords : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun i j ↦ (X j ᵥ* R⁻¹) (r i)

theorem det_single (h : R.det ≠ 0) (i a : Fin 4) :
    (R.updateRow (r i) (X a)).det = R.det * coords R r X i a :=
  one_row R h (r i) (X a)

theorem det_double (h : R.det ≠ 0) (i j a b : Fin 4) (hij : i ≠ j) :
    ((R.updateRow (r i) (X a)).updateRow (r j) (X b)).det =
      R.det * (coords R r X i a * coords R r X j b - coords R r X i b * coords R r X j a) :=
  two_rows R h (r i) (r j) (X a) (X b) (r.injective.ne hij)

theorem det_four (h : R.det ≠ 0) (M : Matrix E E ℝ) (hin : ∀ i, M (r i) = X i)
    (hout : ∀ k, (∀ i, k ≠ r i) → M k = R k) :
    M.det = R.det * (coords R r X).det :=
  det_rows R r X h M hin hout

theorem det_three (h : R.det ≠ 0) (i : Fin 4) (M : Matrix E E ℝ)
    (hin : ∀ j, j ≠ i → M (r j) = X j)
    (hout : ∀ k, (∀ j, j ≠ i → k ≠ r j) → M k = R k) :
    M.det = R.det * ((coords R r X).submatrix i.succAbove i.succAbove).det := by
  let s : Fin 3 ↪ E := ⟨r ∘ i.succAbove, r.injective.comp (Fin.succAbove_right_injective)⟩
  refine det_rows R s (X ∘ i.succAbove) h M (fun j ↦ hin _ (Fin.succAbove_ne i j)) ?_
  intro k hk
  apply hout k
  intro j hj
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
  exact hk l

/-- The two-row identity with no invertibility assumption on the original
matrix. Use the nonsingular one-row replacement itself as the base. -/
theorem det_double_mul (i j a b : Fin 4) (hij : i ≠ j)
    (hs : (R.updateRow (r i) (X a)).det ≠ 0) :
    R.det * ((R.updateRow (r i) (X a)).updateRow (r j) (X b)).det =
      (R.updateRow (r i) (X a)).det * (R.updateRow (r j) (X b)).det -
      (R.updateRow (r i) (X b)).det * (R.updateRow (r j) (X a)).det := by
  have h := r.injective.ne hij
  let S := R.updateRow (r i) (X a)
  have he :
      S.det * ((S.updateRow (r i) (R (r i))).updateRow (r j) (X b)).det =
        (S.updateRow (r i) (R (r i))).det * (S.updateRow (r j) (X b)).det -
        (S.updateRow (r i) (X b)).det * (S.updateRow (r j) (R (r i))).det := by
    rw [two_rows S hs _ _ _ _ h, one_row S hs, one_row S hs, one_row S hs, one_row S hs]
    ring
  simp only [S, updateRow_idem, updateRow_eq_self, swap_sign R (r i) (r j) h] at he
  linarith only [he]

end

end SmallBier
