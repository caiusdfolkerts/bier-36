module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SmallBier

open Matrix

/-- Moving a replacement row from one slot to another by a transposition changes
the sign of the determinant. -/
theorem swap_sign {E : Type*} [Fintype E] [DecidableEq E] (R : Matrix E E ℝ)
    (i j : E) (h : i ≠ j) (x : E → ℝ) :
    ((R.updateRow i x).updateRow j (R i)).det = -(R.updateRow j x).det := by
  have he : (R.updateRow i x).updateRow j (R i) =
      (R.updateRow j x).submatrix (Equiv.swap i j) id := by
    ext a b
    by_cases ha : a = i
    · subst a
      simp [updateRow_ne h]
    by_cases hb : a = j
    · subst a
      simp [updateRow_ne h]
    simp [Equiv.swap_apply_of_ne_of_ne ha hb, updateRow_ne ha, updateRow_ne hb]
  rw [he, det_permute, Equiv.Perm.sign_swap h]
  simp

end SmallBier
