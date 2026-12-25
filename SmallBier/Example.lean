module

public import SmallBier.Planes
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Defs

/-!
# The Bier sphere of the two-plane complex

A face consists of unprimed labels from the complex and primed labels from
the Alexander dual, with disjoint underlying sets. We include the empty face.
-/

@[expose] public section

namespace SmallBier

def bier : Set (Finset (E ⊕ E)) :=
  {s | K s.toLeft ∧ ¬ K s.toRightᶜ ∧ Disjoint s.toLeft s.toRight}

theorem bier_downward {s t : Finset (E ⊕ E)} (hst : s ⊆ t) (ht : t ∈ bier) :
    s ∈ bier := by
  have hl := Finset.toLeft_subset_toLeft hst
  have hr := Finset.toRight_subset_toRight hst
  exact ⟨K_downward hl ht.1, fun h ↦ ht.2.1 (K_downward (Finset.compl_subset_compl.mpr hr) h),
    ht.2.2.mono hl hr⟩

theorem singleton_mem_bier (v : E ⊕ E) : {v} ∈ bier := by
  cases v with
  | inl i =>
    change K {i} ∧ ¬ K (∅ : Finset E)ᶜ ∧ Disjoint ({i} : Finset E) ∅
    rw [K_selfDual, not_not]
    exact ⟨K_of_card_lt (by simp), K_of_card_lt (by simp), by simp⟩
  | inr i =>
    change K ∅ ∧ ¬ K ({i} : Finset E)ᶜ ∧ Disjoint (∅ : Finset E) {i}
    rw [K_selfDual, not_not]
    exact ⟨K_of_card_lt (by simp), K_of_card_lt (by simp), by simp⟩

theorem bier_vertex_count : {v : E ⊕ E | {v} ∈ bier}.ncard = 36 := by
  simp [singleton_mem_bier, Nat.card_eq_fintype_card, Fintype.card_sum]

/-- Take all nine unprimed labels of the first plane and eight primed labels
of the second. No face can use all eighteen labels, since its two halves
would then give contradictory membership tests in the input complex. -/
theorem bier_max_card : IsGreatest (Finset.card '' bier) 17 := by
  constructor
  · let A : Finset E := (Finset.univ : Finset V).disjSum (∅ : Finset V)
    have ha : A.card = 9 := by simp [A, V]
    have hL : A.toLeft = Finset.univ := Finset.toLeft_disjSum
    have hk : K A := by simp [K, ha, hL, V]
    obtain ⟨B, hb, hcard⟩ := Finset.exists_subset_card_eq (s := Aᶜ) (n := 8)
      (by rw [Finset.card_compl, card_E, ha]; decide)
    refine ⟨A.disjSum B, ?_, by rw [Finset.card_disjSum, ha, hcard]⟩
    simp only [bier, Set.mem_ofPred_eq, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    exact ⟨hk, fun h ↦ (K_selfDual B).mp h (K_of_card_lt (by omega)),
      Finset.subset_compl_iff_disjoint_left.mp hb⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hlt : s.toLeft ⊂ s.toRightᶜ :=
      ⟨Finset.subset_compl_iff_disjoint_right.mpr hs.2.2, fun h ↦ hs.2.1 (K_downward h hs.1)⟩
    have h := Finset.card_lt_card hlt
    rw [Finset.card_compl, card_E] at h
    rw [← Finset.card_toLeft_add_card_toRight]
    omega

end SmallBier
