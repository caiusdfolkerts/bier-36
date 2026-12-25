module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith

/-!
# Logarithms of the transversal determinants

A vanishing determinant may occur on the left of a strict product inequality.
We give it a finite weight below all the relevant sums of ordinary logarithms.
This avoids perturbing the realization.
-/

@[expose] public section

namespace SmallBier

variable {E : Type*} [Fintype E]

noncomputable def logBound (v : Finset E → ℝ) : ℝ :=
  ∑ a, |Real.log (|v a|)|

/-- A logarithmic weight that also works when some determinants vanish. -/
noncomputable def safeLog (v : Finset E → ℝ) (a : Finset E) : ℝ :=
  if |v a| = 0 then -(6 * logBound v + 1) else Real.log |v a|

theorem safeLog_congr {v v' : Finset E → ℝ} (e : Equiv.Perm (Finset E))
    (h : ∀ a, |v a| = |v' (e a)|) (a : Finset E) :
    safeLog v a = safeLog v' (e a) := by
  have hb : logBound v = logBound v' := by
    unfold logBound
    simp_rw [h]
    exact Equiv.sum_comp e (fun b ↦ |Real.log (|v' b|)|)
  unfold safeLog
  rw [hb, h]

private theorem abs_log_le_logBound (v : Finset E → ℝ) (a : Finset E) :
    |Real.log (|v a|)| ≤ logBound v :=
  Finset.single_le_sum (f := fun b ↦ |Real.log (|v b|)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)

private theorem safeLog_eq {v : Finset E → ℝ} {a : Finset E} (ha : v a ≠ 0) :
    safeLog v a = Real.log |v a| :=
  ite_eq_right (abs_ne_zero.mpr ha)

private theorem logProduct (v : Finset E → ℝ) (j : Finset E) (t : Fin 4 → Finset E)
    (hj : v j ≠ 0) (ht : ∀ i, v (t i) ≠ 0) :
    Real.log (|v j| ^ 2 * (∏ i, |v (t i)|)) =
      2 * safeLog v j + ∑ i, safeLog v (t i) := by
  have hp : ∀ i ∈ Finset.univ, |v (t i)| ≠ 0 := fun i _ ↦ abs_ne_zero.mpr (ht i)
  rw [Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr hj)) (Finset.prod_ne_zero_iff.mpr hp),
    Real.log_pow, Real.log_prod hp, safeLog_eq hj]
  simp [safeLog_eq, ht]

theorem safeLog_lt (v : Finset E → ℝ) (j l : Finset E) (s t : Fin 4 → Finset E)
    (h : |v l| ^ 2 * (∏ i, |v (s i)|) < |v j| ^ 2 * (∏ i, |v (t i)|))
    (hs : ∀ i, v (s i) ≠ 0) :
    2 * safeLog v l + ∑ i, safeLog v (s i) <
      2 * safeLog v j + ∑ i, safeLog v (t i) := by
  have hp : 0 < ∏ i, |v (s i)| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hs i)
  have hright := (mul_nonneg (sq_nonneg _) hp.le).trans_lt h
  have hj : v j ≠ 0 := by
    intro hj
    simp [hj] at hright
  have ht : ∀ i, v (t i) ≠ 0 := by
    intro i hi
    have hz : ∏ k, |v (t k)| = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hz] at hright
  by_cases hl : v l = 0
  · have hzero : safeLog v l = -(6 * logBound v + 1) := by simp [safeLog, hl]
    have hupper : (∑ i, safeLog v (s i)) ≤ 4 * logBound v := by
      calc
        _ ≤ ∑ _ : Fin 4, logBound v := Finset.sum_le_sum fun i _ ↦ by
          rw [safeLog_eq (hs i)]
          exact (abs_le.mp (abs_log_le_logBound v (s i))).2
        _ = _ := by simp
    have hlower : -(4 * logBound v) ≤ ∑ i, safeLog v (t i) := by
      calc
        _ = ∑ _ : Fin 4, -logBound v := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
          rw [safeLog_eq (ht i)]
          exact (abs_le.mp (abs_log_le_logBound v (t i))).1
    rw [hzero, safeLog_eq hj]
    linarith only [hupper, hlower, (abs_le.mp (abs_log_le_logBound v j)).1,
      (abs_nonneg _).trans (abs_log_le_logBound v j)]
  · rw [← logProduct v l s hl hs, ← logProduct v j t hj ht]
    exact Real.log_lt_log (mul_pos (pow_pos (abs_pos.mpr hl) _) hp) h

end SmallBier
