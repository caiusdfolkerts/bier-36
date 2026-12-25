module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# A self-dual complex on two affine planes

The two summands of `E` are disjoint copies of the nine points of the affine
plane over $\mathbb F_3$. The complex contains every set of at most eight
points, no set of ten points, and one set from each complementary pair
of nine-sets.
-/

@[expose] public section

namespace SmallBier

abbrev V := Fin 9
abbrev E := V ⊕ V

theorem card_E : Fintype.card E = 18 := by simp [E, V]

/-- The point $(x,y)$ of the affine plane over $\mathbb F_3$ has label $3x+y$. -/
def lines : Finset (Finset V) :=
  {{0,1,2}, {3,4,5}, {6,7,8}, {0,3,6}, {1,4,7}, {2,5,8},
   {0,4,8}, {1,5,6}, {2,3,7}, {0,5,7}, {1,3,8}, {2,4,6}}

/-- Whether a set contains a line. -/
def isLine (s : Finset V) : Bool := decide (∃ l ∈ lines, l ⊆ s)

/-- On a $4+5$ split, use the four selected points of the first plane and the
four omitted points of the second. Include the set when exactly one of these
four-sets contains a line. On a $5+4$ split the rule is reversed. -/
def K (s : Finset E) : Prop :=
  s.card < 9 ∨ (s.card = 9 ∧
    (if s.toLeft.card = 4 then isLine s.toLeft ≠ isLine s.toRightᶜ
     else if s.toLeft.card = 5 then isLine s.toLeftᶜ = isLine s.toRight
     else 6 ≤ s.toLeft.card))

instance (s : Finset E) : Decidable (K s) := by unfold K; infer_instance

theorem K_of_card_lt {s : Finset E} (hs : s.card < 9) : K s := Or.inl hs

theorem not_K_of_card_gt {s : Finset E} (hs : 9 < s.card) : ¬ K s := by
  rintro (h | ⟨h, _⟩) <;> omega

theorem K_downward {s t : Finset E} (hst : s ⊆ t) (ht : K t) : K s := by
  rcases hst.eq_or_ssubset with rfl | h
  · exact ht
  apply K_of_card_lt
  have := Finset.card_lt_card h
  rcases ht with ht | ⟨ht, _⟩ <;> omega

/-- The complex agrees with its Alexander dual. -/
theorem K_selfDual (s : Finset E) : K sᶜ ↔ ¬ K s := by
  have hL : sᶜ.toLeft = s.toLeftᶜ := by ext; simp
  have hR : sᶜ.toRight = s.toRightᶜ := by ext; simp
  simp only [K, hL, hR, Finset.card_compl, card_E, compl_compl]
  have hv : Fintype.card V = 9 := by simp [V]
  have hle := Finset.card_le_univ s.toLeft
  rw [hv] at hle
  rw [hv]
  split_ifs <;> grind

end SmallBier
