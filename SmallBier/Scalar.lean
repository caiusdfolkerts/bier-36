module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The scalar estimate for the four-by-four determinant after balancing the first row
and column by a positive diagonal similarity. -/

@[expose] public section

namespace SmallBier

private lemma quad_nonneg {p q : ℝ} (hp : 0 < p) (hpq : 1 ≤ p * q) (X Y : ℝ) :
    0 ≤ p * X^2 + q * Y^2 - 2 * X * Y := by
  refine nonneg_of_mul_nonneg_right ?_ hp
  calc
    0 ≤ (p * X - Y)^2 + (p * q - 1) * Y^2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hpq) (sq_nonneg _))
    _ = _ := by ring

/-- Peel off one pair of variables. The gap is a positive multiple of a
positive semidefinite quadratic form. -/
private lemma peel {p q x u : ℝ} (hp : 0 < p) (hpq : 1 ≤ p * q)
    (hxu : 1 < x * u) (X Y : ℝ) :
    p * ((1 + x) * X)^2 + q * ((1 + u) * Y)^2 + 2 * ((1 + x) * X) * ((1 + u) * Y) ≤
      (2 + x + u) * (p * x * X^2 + q * u * Y^2 + 2 * X * Y) := by
  apply sub_nonneg.mp
  calc
    0 ≤ (x * u - 1) * (p * X^2 + q * Y^2 - 2 * X * Y) :=
      mul_nonneg (sub_nonneg.mpr hxu.le) (quad_nonneg hp hpq X Y)
    _ = _ := by ring

private lemma product_estimate {x y z u v w : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxu : 1 < x * u) (hyv : 1 < y * v) (hzw : 1 < z * w) :
    ((1 + x) * (1 + y) * (1 + z) + (1 + u) * (1 + v) * (1 + w))^2 ≤
      (2 + x + u) * (2 + y + v) * (2 + z + w) * (2 + x * y * z + u * v * w) := by
  have hxy : 1 ≤ x * y * (u * v) := by
    rw [mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le hxu.le hyv.le
  have hs := peel (p := 1) (q := 1) one_pos (by norm_num) hxu
    ((1 + y) * (1 + z)) ((1 + v) * (1 + w))
  have ht := peel hx hxu.le hyv (1 + z) (1 + w)
  have hr := peel (mul_pos hx hy) hxy hzw 1 1
  have hsx : 0 < 2 + x + u := by positivity
  have hsy : 0 < 2 + y + v := by positivity
  simp only [one_mul] at hs
  simp only [mul_one, one_pow] at hr
  calc
    _ = ((1 + x) * ((1 + y) * (1 + z)))^2 + ((1 + u) * ((1 + v) * (1 + w)))^2 +
        2 * ((1 + x) * ((1 + y) * (1 + z))) * ((1 + u) * ((1 + v) * (1 + w))) := by
      simp only [add_sq, mul_assoc]
      ac_rfl
    _ ≤ _ := hs
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hsx.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hsy.le) hsx.le
    _ = _ := by
      simp only [mul_assoc, add_assoc, add_comm, add_left_comm]

/-- Weighted Cauchy–Schwarz in three variables. -/
private lemma weighted_sq (A B C : ℝ) {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    (A * X + B * Y + C * Z)^2 ≤ (X + Y + Z) * (A^2 * X + B^2 * Y + C^2 * Z) := by
  apply sub_nonneg.mp
  calc
    0 ≤ X * Y * (A - B)^2 + Y * Z * (B - C)^2 + Z * X * (C - A)^2 := by positivity
    _ = _ := by ring

private lemma product_lower {A B C X Y Z : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    A^2 * X + B^2 * Y + C^2 * Z ≤ (B + C + X) * (C + A + Y) * (A + B + Z) := by
  apply sub_nonneg.mp
  ring_nf
  positivity

private lemma middle_lower {b c x u : ℝ} (hb : 1 < b) (hc : 1 < c)
    (hx : 0 < x) (hu : 0 < u) :
    (b^2 - 1) + (c^2 - 1) + (x * u - 1) < b^2 + c^2 + (x * u - 1) + b * c * (x + u) := by
  have hb' : 0 < b := zero_lt_one.trans hb
  have hc' : 0 < c := zero_lt_one.trans hc
  have h : 0 < b * c * (x + u) := by positivity
  linarith only [h]

private lemma pair_lower {b c x u : ℝ} (hxu : 1 < x * u) :
    b * c * (2 + x + u) < b^2 + c^2 + (x * u - 1) + b * c * (x + u) := by
  linarith only [sq_nonneg (b - c), hxu]

private lemma det_bound {a b c x y z u v w : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    2 + x*y*z + u*v*w + b*c * (x + u + y*z + v*w) + c*a * (y + v + z*x + w*u) + a*b * (z + w + x*y + u*v) ≤
      a * b * c * ((1 + x) * (1 + y) * (1 + z) + (1 + u) * (1 + v) * (1 + w)) := by
  have ha' : 0 < a := zero_lt_one.trans ha
  have hb' : 0 < b := zero_lt_one.trans hb
  have hc' : 0 < c := zero_lt_one.trans hc
  have habc := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ha.le hb.le) hc.le
  have hs := mul_le_mul_of_nonneg_right habc (show (0 : ℝ) ≤ 2 + x*y*z + u*v*w by positivity)
  have ht := mul_le_mul_of_nonneg_right ha.le
    (show 0 ≤ b * c * (x + u + y * z + v * w) by positivity)
  have hr := mul_le_mul_of_nonneg_right hb.le
    (show 0 ≤ c * a * (y + v + z * x + w * u) by positivity)
  have hf := mul_le_mul_of_nonneg_right hc.le
    (show 0 ≤ a * b * (z + w + x * y + u * v) by positivity)
  linarith only [hs, ht, hr, hf]

set_option maxHeartbeats 800000 in
/-- The square of the negative determinant is smaller than the product of the
four negative principal minors of order three. -/
theorem scalar_ineq (a b c x y z u v w : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hxu : 1 < x * u) (hyv : 1 < y * v) (hzw : 1 < z * w) :
    (2 + x*y*z + u*v*w - ((a^2 - 1) * (x*u - 1) + (b^2 - 1) * (y*v - 1) + (c^2 - 1) * (z*w - 1)) +
        b*c * (x + u + y*z + v*w) + c*a * (y + v + z*x + w*u) + a*b * (z + w + x*y + u*v))^2 <
      (2 + x * y * z + u * v * w + (x * u - 1) + (y * v - 1) + (z * w - 1)) *
      (b^2 + c^2 + (x * u - 1) + b * c * (x + u)) *
      (c^2 + a^2 + (y * v - 1) + c * a * (y + v)) *
      (a^2 + b^2 + (z * w - 1) + a * b * (z + w)) := by
  have ha' : 0 < a := zero_lt_one.trans ha
  have hb' : 0 < b := zero_lt_one.trans hb
  have hc' : 0 < c := zero_lt_one.trans hc
  have hA : 0 < a^2 - 1 := by nlinarith only [ha]
  have hB : 0 < b^2 - 1 := by nlinarith only [hb]
  have hC : 0 < c^2 - 1 := by nlinarith only [hc]
  have hX := sub_pos.mpr hxu
  have hY := sub_pos.mpr hyv
  have hZ := sub_pos.mpr hzw
  let D := 2 + x*y*z + u*v*w - ((a^2 - 1) * (x*u - 1) + (b^2 - 1) * (y*v - 1) + (c^2 - 1) * (z*w - 1)) +
        b*c * (x + u + y*z + v*w) + c*a * (y + v + z*x + w*u) + a*b * (z + w + x*y + u*v)
  let Q := 2 + x * y * z + u * v * w + (x * u - 1) + (y * v - 1) + (z * w - 1)
  let P := b^2 + c^2 + (x * u - 1) + b * c * (x + u)
  let R := c^2 + a^2 + (y * v - 1) + c * a * (y + v)
  let S := a^2 + b^2 + (z * w - 1) + a * b * (z + w)
  have hQ : 0 < Q := by unfold Q; positivity
  have hP : 0 < P := by unfold P; positivity
  have hR : 0 < R := by unfold R; positivity
  have hS : 0 < S := by unfold S; positivity
  -- D is the negative determinant. Q, P, R and S are the four negative minors.
  change D^2 < Q * P * R * S
  by_cases hD : D ≤ 0
  · let L := (a^2 - 1) * (x * u - 1) + (b^2 - 1) * (y * v - 1) + (c^2 - 1) * (z * w - 1)
    have hL : 0 < L := by unfold L; positivity
    have hDL : -D < L := by
      have hh : 0 < 2 + x*y*z + u*v*w + b*c * (x + u + y*z + v*w) + c*a * (y + v + z*x + w*u) +
          a * b * (z + w + x * y + u * v) := by positivity
      unfold D L
      linarith only [hh]
    have hV : (x * u - 1) + (y * v - 1) + (z * w - 1) ≤ Q := by
      have h : 0 < 2 + x * y * z + u * v * w := by positivity
      unfold Q
      linarith only [h]
    have hprod :
        (a^2 - 1)^2 * (x*u - 1) + (b^2 - 1)^2 * (y*v - 1) + (c^2 - 1)^2 * (z*w - 1) ≤ P*R*S := by
      refine (product_lower hA hB hC hX hY hZ).trans ?_
      exact mul_le_mul
        (mul_le_mul (middle_lower hb hc hx hu).le (middle_lower hc ha hy hv).le
          (by positivity) hP.le)
        (middle_lower ha hb hz hw).le (by positivity) (mul_pos hP hR).le
    calc
      D^2 < L^2 := sq_lt_sq' (by linarith only [hDL]) (hD.trans_lt hL)
      _ ≤ _ := weighted_sq (a^2 - 1) (b^2 - 1) (c^2 - 1) hX hY hZ
      _ ≤ Q * (P * R * S) := mul_le_mul hV hprod (by positivity) hQ.le
      _ = _ := by simp only [mul_assoc]
  · have hU : D ≤ a * b * c * ((1 + x) * (1 + y) * (1 + z) + (1 + u) * (1 + v) * (1 + w)) := by
      refine le_trans ?_ (det_bound ha hb hc hx hy hz hu hv hw)
      have hh : 0 < (a^2 - 1) * (x*u - 1) + (b^2 - 1) * (y*v - 1) + (c^2 - 1) * (z*w - 1) := by
        positivity
      unfold D
      linarith only [hh]
    have hQ' : 2 + x * y * z + u * v * w < Q := by
      unfold Q
      linarith only [hX, hY, hZ]
    calc
      D^2 ≤ (a * b * c * ((1 + x) * (1 + y) * (1 + z) + (1 + u) * (1 + v) * (1 + w)))^2 :=
        pow_le_pow_left₀ (le_of_not_ge hD) hU _
      _ = (a*b*c)^2 * ((1 + x) * (1 + y) * (1 + z) + (1 + u) * (1 + v) * (1 + w))^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (product_estimate hx hy hu hv hxu hyv hzw) (sq_nonneg (a * b * c))
      _ = (2 + x*y*z + u*v*w) * (b*c * (2 + x + u)) * (c*a * (2 + y + v)) * (a*b * (2 + z + w)) := by
        rw [sq]
        ac_rfl
      _ < Q * P * R * S := mul_lt_mul
        (mul_lt_mul (mul_lt_mul hQ' (pair_lower hxu).le (by positivity) hQ.le)
          (pair_lower hyv).le (by positivity) (mul_pos hQ hP).le)
        (pair_lower hzw).le (by positivity) (mul_pos (mul_pos hQ hP) hR).le

end SmallBier
