module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import SmallBier.Basic
public import SmallBier.Orbits

/-!
# Two incompatible four-label tests

Pair a test with the test on the opposite seven-set, then subtract the same
pair of tests with the planes swapped. Summing over the two independent
affine groups leaves one term, with opposite signs for the two choices of type.
-/

@[expose] public section

namespace SmallBier
namespace Averaging

open scoped Classical
noncomputable section

variable (f : Finset E → ℝ)

/-- Symmetrisation by complementation. -/
def symm (s : Finset E) : ℝ := f s + f sᶜ

/-- Antisymmetrisation by interchanging the two planes. -/
def alt (A B : Finset V) : ℝ :=
  symm f (A.disjSum B) - symm f (B.disjSum A)

/-- Sum over the affine groups of the two planes independently. -/
def avg (A B : Finset V) : ℝ :=
  ∑ g : G, ∑ h : G, alt f (act g A) (act h B)

theorem avg_swap (A B : Finset V) : avg f A B = -avg f B A := by
  unfold avg
  rw [Finset.sum_comm]
  simp [alt]

theorem avg_self (A : Finset V) : avg f A A = 0 := by
  linarith [avg_swap f A A]

theorem act_mul (g h : G) (A : Finset V) : act g (act h A) = act (g * h) A := by
  unfold act
  rw [Finset.map_map]
  rfl

theorem avg_left {A B : Finset V} (o : SameOrbit A B) (C : Finset V) :
    avg f A C = avg f B C := by
  rcases o with ⟨σ, rfl⟩
  unfold avg
  symm
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun g => by
    simp only [act_mul, Equiv.coe_mulRight]

theorem avg_right {A B : Finset V} (o : SameOrbit A B) (C : Finset V) :
    avg f C A = avg f C B := by
  rw [avg_swap f C A, avg_swap f C B, avg_left f o C]

theorem orbit_compl {A B : Finset V} (o : SameOrbit A B) : SameOrbit Aᶜ Bᶜ := by
  rcases o with ⟨σ, rfl⟩
  refine ⟨σ, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := σ.val.surjective x
  simp [act]

/-- The opposite test exchanges base and top and turns each deletion into an
insertion after taking complements. -/
theorem pair (g h : G) (t s : Bool) :
    D f (J g h t s false) (L g h t s) - D f (J g h t s true) (L g h t s) =
      2 * (symm f (J g h t s true) - symm f (J g h t s false)) +
      ∑ i, (symm f (insert (L g h t s i) (J g h t s false)) -
            symm f (insert (L g h t s i) (J g h t s true))) := by
  simp only [D, partition, Bool.not_false, Bool.not_true, symm, Finset.compl_insert,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem ins_left (a : V) (A B : Finset V) :
    insert (Sum.inl a) (A.disjSum B) = (insert a A).disjSum B := by
  ext x
  cases x <;> simp

theorem ins_right (a : V) (A B : Finset V) :
    insert (Sum.inr a) (A.disjSum B) = A.disjSum (insert a B) := by
  ext x
  cases x <;> simp

theorem act_ins (g : G) (a : V) (A : Finset V) :
    insert (g.val a) (act g A) = act g (insert a A) := by
  simp [act]

/-- Combine the four strict inequalities before summing over the group. -/
theorem pointwise (hf : Tests f) (t : Bool) (g h : G) :
    2 * (alt f (act g (Q t)) (act h (W t)) - alt f (act g (P t)) (act h T)) +
      (alt f (act g (Q t)ᶜ) (act h T) - alt f (act g (P t)ᶜ) (act h (W t))) +
      (∑ i : Fin 3, (alt f (act g (P t)) (act h (insert (u t i) T)) -
        alt f (act g (Q t)) (act h (insert (u t i) (W t))))) < 0 := by
  have H (s c : Bool) := hf _ _ (card_J g h t s c) (L_notMem_J g h t s c)
  have h₁ := (H false false).1 fun i j hij ↦ by rw [K_pair _ _ _ _ _ i j hij]; decide
  have h₂ := (H false true).2 fun i j hij ↦ by rw [K_pair _ _ _ _ _ i j hij]; decide
  have h₃ := (H true false).2 fun i j hij ↦ by rw [K_pair _ _ _ _ _ i j hij]; decide
  have h₄ := (H true true).1 fun i j hij ↦ by rw [K_pair _ _ _ _ _ i j hij]; decide
  have hlt := sub_neg.mpr (lt_trans (sub_neg.mpr (lt_trans h₁ h₂))
    (sub_pos.mpr (lt_trans h₄ h₃)))
  rw [pair, pair] at hlt
  simp only [Fin.sum_univ_succ (n := 3), L_zero, L_succ, J, Bool.false_eq_true,
    ite_false, ite_true, ins_left, ins_right, act_ins, insert_z_P, insert_z_Q, Finset.sum_sub_distrib] at hlt
  simp only [alt, Finset.sum_sub_distrib]
  linarith only [hlt]

/-- On averaging, all terms cancel except the three copies of the ordered
pair of four-sets of different types. -/
theorem negative (hf : Tests f) (t : Bool) : avg f (P t) (P (!t)) < 0 := by
  have h : 2 * (avg f (Q t) (W t) - avg f (P t) T) +
      (avg f (Q t)ᶜ T - avg f (P t)ᶜ (W t)) +
      (∑ i : Fin 3, (avg f (P t) (insert (u t i) T) -
        avg f (Q t) (insert (u t i) (W t)))) < 0 := by
    simp only [Fin.sum_univ_three, avg, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_neg (fun g _ ↦ Finset.sum_neg (fun h _ ↦ ?_) Finset.univ_nonempty)
      Finset.univ_nonempty
    simpa only [Fin.sum_univ_three] using pointwise f hf t g h
  simp_rw [← avg_left f (samePQ t), ← avg_right f (sameTW t),
    ← avg_left f (orbit_compl (samePQ t)), avg_right f (sameTr t _),
    avg_right f (sameWr t _), avg_self] at h
  simp at h
  linarith

end
end Averaging

open Averaging in
/-- No weight function can satisfy all the local four-label tests. -/
theorem contradiction (f : Finset E → ℝ) (hf : Tests f) : False := by
  have h := negative f hf false
  have h' := negative f hf true
  rw [avg_swap] at h
  simp only [Bool.not_true, Bool.not_false] at h h'
  linarith

end SmallBier
