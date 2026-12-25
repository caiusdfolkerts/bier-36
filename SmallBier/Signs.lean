module

public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Ring
public import SmallBier.Minors
public import SmallBier.Matrix
public import SmallBier.Swap

/-!
# Four-label test from supporting facets

The proof uses the two-row identity before taking coordinates. Its strict sign
forces the base determinant to be nonzero, so no perturbation is necessary.
-/

@[expose] public section

namespace SmallBier

open Matrix

private theorem same_sign {a b c : ℝ} (h : a * b < 0) (h' : c * b < 0) :
    0 < a * c := by
  rw [mul_neg_iff] at h h'
  rw [mul_pos_iff]
  grind

private theorem transfer_neg {a b c : ℝ} (h : 0 < a * b) (h' : b * c < 0) :
    a * c < 0 := by
  rw [mul_pos_iff] at h
  rw [mul_neg_iff] at h' ⊢
  grind

private theorem transfer_pos {a b c : ℝ} (h : 0 < a * b) (h' : 0 < b * c) :
    0 < a * c := by
  rw [mul_pos_iff] at h h' ⊢
  grind

private theorem pos_factor {a b : ℝ} (h : 0 < a * (a * b)) :
    0 < b := by
  rw [← mul_assoc, ← sq] at h
  exact pos_of_mul_pos_right h (sq_nonneg a)

private theorem neg_factor {a b : ℝ} (h : a * (a * b) < 0) :
    b < 0 := by
  rw [← mul_assoc, ← sq] at h
  exact Left.neg_of_mul_neg_right h (sq_nonneg a)

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A crossing facet is obtained after replacing row $i$ and removing row $j$.
The two sign conditions test the exterior vertices $-X_k$ and $R_i$, respectively.
The determinant of the full replacement may vanish. -/
theorem four_test (R : Matrix E E ℝ) (r : Fin 4 ↪ E) (X : Fin 4 → E → ℝ)
    (M : Matrix E E ℝ) (N : Fin 4 → Matrix E E ℝ)
    (hx : ∀ i j k, i ≠ j → i ≠ k →
      (R.updateRow (r i) (X i)).det * ((R.updateRow (r i) (X i)).updateRow (r j) (X k)).det < 0)
    (hp : ∀ i j, i ≠ j →
      (R.updateRow (r i) (X i)).det * ((R.updateRow (r i) (X i)).updateRow (r j) (R (r i))).det > 0)
    (hM : ∀ i, M (r i) = X i) (hM' : ∀ k, (∀ i, k ≠ r i) → M k = R k)
    (hN : ∀ i j, j ≠ i → N i (r j) = X j)
    (hN' : ∀ i k, (∀ j, j ≠ i → k ≠ r j) → N i k = R k) :
    |M.det| ^ 2 * ∏ i, |(R.updateRow (r i) (X i)).det| <
      |R.det| ^ 2 * ∏ i, |(N i).det| := by
  let s := fun i a ↦ (R.updateRow (r i) (X a)).det
  have same (i j : Fin 4) (hij : i ≠ j) : 0 < s i i * s j j := by
    have h := hx j i i hij.symm hij.symm
    rw [updateRow_comm R (r.injective.ne hij.symm)] at h
    exact same_sign (hx i j j hij hij) h
  have opp (i j : Fin 4) (hij : i ≠ j) : s i i * s j i < 0 := by
    have h := hp i j hij
    rw [swap_sign _ _ _ (r.injective.ne hij), mul_neg, gt_iff_lt, neg_pos] at h
    exact h
  -- The three slots 0, 1, 2 suffice to determine the sign of the base.
  have h02 := same 0 2 (by decide)
  have hs : s 0 0 ≠ 0 := left_ne_zero_of_mul (ne_of_gt h02)
  have hbase : 0 < R.det * s 0 0 := by
    have h₁ := transfer_neg h02 (opp 2 1 (by decide))
    have h₂ := transfer_neg h02 (opp 2 0 (by decide))
    have h₃ : 0 < s 0 2 * s 1 0 :=
      same_sign ((mul_comm _ _).trans_lt h₂) ((mul_comm _ _).trans_lt (opp 0 1 (by decide)))
    refine same_sign ?_ (hx 0 1 2 (by decide) (by decide))
    rw [det_double_mul R r X 0 1 0 2 (by decide) hs]
    exact sub_neg.mpr (h₁.trans h₃)
  have hR : R.det ≠ 0 := left_ne_zero_of_mul (ne_of_gt hbase)
  have hdiag (i : Fin 4) : 0 < R.det * s i i := by
    by_cases hi : i = 0
    · exact hi.symm ▸ hbase
    exact transfer_pos hbase (same 0 i (Ne.symm hi))
  let C := coords R r X
  have hd (i : Fin 4) : 0 < C i i := by
    have h := hdiag i
    unfold s at h
    rw [det_single R r X hR] at h
    exact pos_factor h
  have ho (i j : Fin 4) (hij : i ≠ j) : C i j < 0 := by
    have h := transfer_neg (hdiag j) (opp j i hij.symm)
    unfold s at h
    rw [det_single R r X hR] at h
    exact neg_factor h
  have hpair (i j : Fin 4) (hij : i ≠ j) : C i i * C j j < C i j * C j i := by
    have h := transfer_neg (hdiag i) (hx i j j hij hij)
    rw [det_double R r X hR i j i j hij] at h
    exact sub_neg.mp (neg_factor h)
  have hfour := four C hd ho hpair
  have hsingle (i : Fin 4) : |(R.updateRow (r i) (X i)).det| = |R.det| * C i i := by
    rw [det_single R r X hR, abs_mul, abs_of_pos (hd i)]
  have htriple (i : Fin 4) :
      |(N i).det| = |R.det| * |(C.submatrix i.succAbove i.succAbove).det| := by
    rw [det_three R r X hR i (N i) (hN i) (hN' i), abs_mul]
  simp only [det_four R r X hR M hM hM', hsingle, htriple, abs_mul, mul_pow, sq_abs,
    Finset.prod_mul_distrib]
  have hscale : 0 < R.det ^ 2 * ∏ _ : Fin 4, |R.det| :=
    mul_pos (sq_pos_of_ne_zero hR) (Finset.prod_pos fun _ _ ↦ abs_pos.mpr hR)
  convert mul_lt_mul_of_pos_left hfour hscale using 1 <;> unfold C <;> ring

end SmallBier
