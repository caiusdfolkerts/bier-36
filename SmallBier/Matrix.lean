module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import SmallBier.Scalar

/-!
# Four-by-four determinant inequality

Positive row and column scalings act on both sides by the same factor.
We normalize the diagonal and symmetrize the first row and column, then
apply the scalar inequality to the determinant expansions.
-/

@[expose] public section

namespace SmallBier

noncomputable section

private abbrev Four := Matrix (Fin 4) (Fin 4) ℝ

private def scaled {n : Type} (r c : n → ℝ) (C : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ r i * (c j * C i j)

private theorem det_scaled {n : Type} [Fintype n] [DecidableEq n]
    (r c : n → ℝ) (C : Matrix n n ℝ) :
    (scaled r c C).det = (∏ i, r i * c i) * C.det := by
  change (Matrix.of fun i j ↦ r i * (Matrix.of fun k l ↦ c l * C k l) i j).det = _
  rw [Matrix.det_mul_column, Matrix.det_mul_row, Finset.prod_mul_distrib, mul_assoc]

private theorem prod_deleted (f : Fin 4 → ℝ) :
    (∏ i : Fin 4, ∏ j : Fin 3, f (i.succAbove j)) = (∏ i, f i) ^ 3 := by
  simp only [Fin.prod_univ_four, Fin.prod_univ_three]
  ring!

private theorem of_scaled (C : Four) (r c : Fin 4 → ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i)
    (h : (scaled r c C).det ^ 2 * ∏ i, scaled r c C i i <
      ∏ i : Fin 4, |((scaled r c C).submatrix i.succAbove i.succAbove).det|) :
    C.det ^ 2 * ∏ i, C i i < ∏ i : Fin 4, |(C.submatrix i.succAbove i.succAbove).det| := by
  have hp : 0 < ∏ i, r i * c i :=
    Finset.prod_pos fun i _ ↦ mul_pos (hr i) (hc i)
  have hdel (i : Fin 4) :
      |((scaled r c C).submatrix i.succAbove i.succAbove).det| =
      (∏ j, r (i.succAbove j) * c (i.succAbove j)) *
        |(C.submatrix i.succAbove i.succAbove).det| := by
    change |(scaled (r ∘ i.succAbove) (c ∘ i.succAbove)
      (C.submatrix i.succAbove i.succAbove)).det| = _
    rw [det_scaled, abs_mul]
    simp only [Function.comp_apply]
    rw [abs_of_pos (Finset.prod_pos fun j _ ↦
      mul_pos (hr (i.succAbove j)) (hc (i.succAbove j)))]
  have hd : (∏ i, scaled r c C i i) = (∏ i, r i * c i) * ∏ i, C i i := by
    simp only [scaled, Matrix.of_apply, Finset.prod_mul_distrib, mul_assoc]
  simp only [det_scaled, hd, hdel] at h
  rw [Finset.prod_mul_distrib (f := fun i : Fin 4 ↦ ∏ j, r (i.succAbove j) * c (i.succAbove j)),
    prod_deleted (fun i ↦ r i * c i)] at h
  apply lt_of_mul_lt_mul_left _ (pow_pos hp 3).le
  convert h using 1
  ring

set_option maxHeartbeats 1500000 in
private theorem det_form (a b c x y z u v w : ℝ) :
    let Z : Four := !![1, -a, -b, -c; -a, 1, -z, -v; -b, -w, 1, -x; -c, -y, -u, 1]
    (-Z.det) = 2 + x*y*z + u*v*w - ((a^2-1)*(x*u-1)+(b^2-1)*(y*v-1)+(c^2-1)*(z*w-1)) +
      b*c*(x+u+y*z+v*w) + c*a*(y+v+z*x+w*u) + a*b*(z+w+x*y+u*v) := by
  dsimp only
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring!

private def minor (Z : Four) (i : Fin 4) :=
  -(Z.submatrix i.succAbove i.succAbove).det

set_option maxHeartbeats 1500000 in
private theorem normalized (a b c x y z u v w : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hxu : 1 < x*u) (hyv : 1 < y*v) (hzw : 1 < z*w) :
    let Z : Four := !![1, -a, -b, -c; -a, 1, -z, -v; -b, -w, 1, -x; -c, -y, -u, 1]
    Z.det ^ 2 < ∏ i, minor Z i := by
  dsimp only
  rw [Fin.prod_univ_four, ← neg_sq, det_form]
  convert scalar_ineq a b c x y z u v w ha hb hc hx hy hz hu hv hw hxu hyv hzw using 1
  congr 1
  · congr 1
    · congr 1
      all_goals
        norm_num [minor, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
        ring!
    · norm_num [minor, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
      ring!
  · norm_num [minor, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    ring!

private theorem symmetric_case (C : Four) (hd : ∀ i, C i i = 1)
    (ho : ∀ i j, i ≠ j → C i j < 0)
    (hp : ∀ i j, i ≠ j → 1 < C i j * C j i)
    (hs : ∀ i, C i 0 = C 0 i) :
    C.det ^ 2 * ∏ i, C i i < ∏ i : Fin 4, |(C.submatrix i.succAbove i.succAbove).det| := by
  simp only [hd, Finset.prod_const_one, mul_one]
  suffices hi : C.det ^ 2 < ∏ i, minor C i by
    have hh := hi.trans_le (le_abs_self _)
    simpa only [Finset.abs_prod, minor, abs_neg] using hh
  have hfirst (i : Fin 4) (hi : i ≠ 0) : 1 < -C 0 i := by
    have h := hp i 0 hi
    rw [hs i] at h
    nlinarith [ho 0 i hi.symm]
  have hneg (i j : Fin 4) (hij : i ≠ j) : 0 < -C i j := neg_pos.mpr (ho i j hij)
  have hpair (i j : Fin 4) (hij : i ≠ j) : 1 < -C i j * -C j i := by
    rw [neg_mul_neg]
    exact hp i j hij
  have hh := normalized _ _ _ _ _ _ _ _ _
    (hfirst 1 (by decide)) (hfirst 2 (by decide)) (hfirst 3 (by decide))
    (hneg 2 3 (by decide)) (hneg 3 1 (by decide)) (hneg 1 2 (by decide))
    (hneg 3 2 (by decide)) (hneg 1 3 (by decide)) (hneg 2 1 (by decide))
    (hpair 2 3 (by decide)) (hpair 3 1 (by decide)) (hpair 1 2 (by decide))
  have he : (!![1, C 0 1, C 0 2, C 0 3; C 0 1, 1, C 1 2, C 1 3;
      C 0 2, C 2 1, 1, C 2 3; C 0 3, C 3 1, C 3 2, 1] : Four) = C := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd, hs]
  simpa only [neg_neg, he] using hh

/-- A strict inequality between the determinant, the diagonal and the
principal three-by-three minors under the four-label sign constraints. -/
theorem four (C : Matrix (Fin 4) (Fin 4) ℝ) (hd : ∀ i, 0 < C i i)
    (ho : ∀ i j, i ≠ j → C i j < 0)
    (hp : ∀ i j, i ≠ j → C i i * C j j < C i j * C j i) :
    C.det ^ 2 * ∏ i, C i i < ∏ i : Fin 4, |(C.submatrix i.succAbove i.succAbove).det| := by
  let r := fun i ↦ Real.sqrt (C 0 i * C 0 0 / (C i 0 * C i i))
  let c := fun i ↦ 1 / (r i * C i i)
  have hr0 : r 0 = 1 := by simp [r, (hd 0).ne']
  have hpos (i : Fin 4) (hi : i ≠ 0) : 0 < C 0 i * C 0 0 / (C i 0 * C i i) :=
    div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (ho 0 i hi.symm) (hd 0))
      (mul_neg_of_neg_of_pos (ho i 0 hi) (hd i))
  have hr (i : Fin 4) : 0 < r i := by
    by_cases hi : i = 0
    · rw [hi, hr0]
      exact zero_lt_one
    exact Real.sqrt_pos.mpr (hpos i hi)
  have hc (i : Fin 4) : 0 < c i := one_div_pos.mpr (mul_pos (hr i) (hd i))
  have hdiag (i : Fin 4) : scaled r c C i i = 1 := by
    simp only [scaled, Matrix.of_apply, c]
    rw [div_mul_eq_mul_div, one_mul, ← mul_div_assoc, div_self (mul_pos (hr i) (hd i)).ne']
  apply of_scaled C r c hr hc
  apply symmetric_case _ hdiag
  · intro i j hij
    exact mul_neg_of_pos_of_neg (hr i) (mul_neg_of_pos_of_neg (hc j) (ho i j hij))
  · intro i j hij
    calc
      1 = scaled r c C i i * scaled r c C j j := by rw [hdiag, hdiag, one_mul]
      _ = (r i * r j * (c i * c j)) * (C i i * C j j) := by
        simp only [scaled, Matrix.of_apply]
        ring
      _ < (r i * r j * (c i * c j)) * (C i j * C j i) :=
        mul_lt_mul_of_pos_left (hp i j hij) (mul_pos (mul_pos (hr i) (hr j)) (mul_pos (hc i) (hc j)))
      _ = scaled r c C i j * scaled r c C j i := by
        simp only [scaled, Matrix.of_apply]
        ring
  · intro i
    by_cases hi : i = 0
    · subst i
      rfl
    have he : r i ^ 2 * (C i 0 * C i i) = C 0 i * C 0 0 :=
      (eq_div_iff (mul_ne_zero (ho i 0 hi).ne (hd i).ne')).mp (Real.sq_sqrt (hpos i hi).le)
    simp only [scaled, Matrix.of_apply, c, hr0, one_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, ← mul_div_assoc,
      div_eq_div_iff (hd 0).ne' (mul_pos (hr i) (hd i)).ne']
    linear_combination he

end

end SmallBier
