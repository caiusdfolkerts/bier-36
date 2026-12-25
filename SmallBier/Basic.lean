module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import SmallBier.Planes

@[expose] public section

namespace SmallBier

noncomputable def D (f : Finset E → ℝ) (J : Finset E) (r : Fin 4 ↪ E) : ℝ :=
  2 * f (J ∪ Finset.univ.image r) + (∑ i, f (insert (r i) J)) -
    2 * f J - ∑ i, f ((J ∪ Finset.univ.image r).erase (r i))

def Tests (f : Finset E → ℝ) : Prop :=
  ∀ (J : Finset E) (r : Fin 4 ↪ E), J.card = 7 → (∀ i, r i ∉ J) →
    ((∀ i j : Fin 4, i ≠ j → ¬ K (insert (r i) (insert (r j) J))) → D f J r < 0) ∧
    ((∀ i j : Fin 4, i ≠ j → K (insert (r i) (insert (r j) J))) → 0 < D f J r)

end SmallBier
