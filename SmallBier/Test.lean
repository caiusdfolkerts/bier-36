module

public import SmallBier.Basic
public import SmallBier.Log
public import SmallBier.Support
public import SmallBier.Signs

/-!
# The four-label test

When every pair is excluded the singletons are precisely the crossings.
Complementation reduces the case of included pairs to the same calculation.
-/
@[expose] public section

namespace SmallBier

noncomputable section
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def volume (x p : ι → ι → ℝ) (A : Finset ι) : ℝ := (frame x p A).det

omit [Fintype ι] in
theorem frame_insert (x p : ι → ι → ℝ) (J : Finset ι) (a : ι) :
    frame x p (insert a J) = (frame x p J).updateRow a (-x a) := by
  ext i k
  by_cases h : i = a
  · subst i
    simp
  · simp [h]

variable {x p : ι → ι → ℝ}

theorem excluded {K : Finset ι → Prop} (K_downward : ∀ {s t}, s ⊆ t → K t → K s)
    (h : Supports K x p) (J : Finset ι) (r : Fin 4 ↪ ι)
    (hc : ∀ i, K (insert (r i) J)) (hd : ∀ i, r i ∉ J)
    (he : ∀ i j, i ≠ j → ¬ K (insert (r i) (insert (r j) J))) :
    let f := safeLog (volume x p)
    2 * f (J ∪ Finset.univ.image r) + (∑ i, f (insert (r i) J)) -
      2 * f J - ∑ i, f ((J ∪ Finset.univ.image r).erase (r i)) < 0 := by
  let R := frame x p J
  let X := fun i ↦ -x (r i)
  let U := J ∪ Finset.univ.image r
  let M := frame x p U
  let N := fun i ↦ frame x p (U.erase (r i))
  have hx (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) :
      (R.updateRow (r i) (X i)).det *
      ((R.updateRow (r i) (X i)).updateRow (r j) (X k)).det < 0 := by
    unfold R X
    rw [← frame_insert]
    exact (crossing (K := K) (x := x) (p := p) K_downward h (insert (r i) J) (r j)
      (by simp [hij.symm, hd]) (hc i)
      (he j i hij.symm)).1 (r k) (by simp [hik.symm, hd])
  have hp (i j : Fin 4) (hij : i ≠ j) :
      0 < (R.updateRow (r i) (X i)).det *
      ((R.updateRow (r i) (X i)).updateRow (r j) (R (r i))).det := by
    have hr : R (r i) = p (r i) := by simp [R, hd]
    rw [hr]
    unfold R X
    rw [← frame_insert]
    exact (crossing (K := K) (x := x) (p := p) K_downward h (insert (r i) J) (r j)
      (by simp [hij.symm, hd]) (hc i)
      (he j i hij.symm)).2 (r i) (by simp)
  have hM (i) : M (r i) = X i := by simp [M, U, X]
  have hM' (k) (hk : ∀ i, k ≠ r i) : M k = R k := by
    have h' : k ∉ Finset.univ.image r := by simp [fun i ↦ (hk i).symm]
    simp [M, R, U, h']
  have hN (i j) (hij : j ≠ i) : N i (r j) = X j := by
    simp [N, U, X, hij]
  have hN' (i k) (hk : ∀ j, j ≠ i → k ≠ r j) : N i k = R k := by
    by_cases hki : k = r i
    · subst k
      simp [N, R, hd]
    · have hn : ∀ j, k ≠ r j := fun j ↦ by
        by_cases heq : j = i
        · exact heq.symm ▸ hki
        · exact hk j heq
      simpa [N, M, hki] using hM' k hn
  have ht := four_test (E := ι) R r X M N hx hp hM hM' hN hN'
  have hs (i : Fin 4) : volume x p (insert (r i) J) ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    rw [volume, frame_insert]
    exact left_ne_zero_of_mul (hx i j j hj.symm hj.symm).ne
  have hlog := safeLog_lt (volume x p) J U (fun i ↦ insert (r i) J)
    (fun i ↦ U.erase (r i)) (by simpa only [volume, frame_insert] using ht) hs
  dsimp only
  exact sub_neg.mpr (sub_lt_iff_lt_add'.mpr hlog)

variable {x p : E → E → ℝ}

/-- Complementation swaps the two copies because the input is self-dual. -/
theorem swapped (h : Supports K x p) : Supports K (-p) (-x) := by
  intro A B ha hb hd
  obtain ⟨l, hl, hl'⟩ := h B A (by simpa [K_selfDual] using hb)
    (by simpa [K_selfDual] using ha) hd.symm
  exact ⟨-l, by simpa using hl', by simpa using hl⟩

theorem opposite (x p : E → E → ℝ) (a : Finset E) :
    safeLog (volume (-p) (-x)) a = safeLog (volume x p) aᶜ := by
  let e : Equiv.Perm (Finset E) := ⟨compl, compl, compl_compl, compl_compl⟩
  refine safeLog_congr e ?_ a
  intro s
  have he : frame (-p) (-x) s = frame x p sᶜ := by
    ext i j
    by_cases hi : i ∈ s <;> simp [hi]
  simp only [volume, he, show e s = sᶜ from rfl]

theorem four_label_tests (h : Supports K x p) : Tests (safeLog (volume x p)) := by
  intro J r hc hd
  refine ⟨excluded K_downward h J r (fun i ↦ K_of_card_lt (by simp [hd, hc])) hd, ?_⟩
  intro hin
  let L := Finset.univ.image r
  let J' := (J ∪ L)ᶜ
  have hL (i) : r i ∈ L := by simp [L]
  have hdis : Disjoint J L := by
    rw [Finset.disjoint_left]
    intro k hk
    simp only [L, Finset.mem_image]
    rintro ⟨i, _, rfl⟩
    exact hd i hk
  have hc' : J'.card = 7 := by
    unfold J'
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdis, hc, card_E,
      show L.card = 4 by simp [L, Finset.card_image_of_injective _ r.injective]]
  have hd' (i) : r i ∉ J' := by simp [J', hL]
  have hu : J' ∪ L = Jᶜ := by
    ext k
    have : k ∈ J → k ∉ L := fun hk ↦ Finset.disjoint_left.mp hdis hk
    simp [J']
    tauto
  have he (i j : Fin 4) (hij : i ≠ j) : ¬ K (insert (r i) (insert (r j) J')) := by
    let s := (insert (r i) (insert (r j) J'))ᶜ
    have ha : s.card = 9 := by simp [s, Finset.card_compl, hd', hc', hij]
    have hj : J ⊆ s := by
      intro k hk
      have hki : k ≠ r i := fun hki ↦ hd i (hki ▸ hk)
      have hkj : k ≠ r j := fun hkj ↦ hd j (hkj ▸ hk)
      simp [s, J', hki, hkj, hk]
    have htwo : (s \ J).card = 2 := by rw [Finset.card_sdiff_of_subset hj, ha, hc]
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp htwo
    have hr (k) (hk : k ∈ s \ J) : ∃ l, r l = k := by
      have hk' := Finset.mem_sdiff.mp hk
      have hm : k ∈ L := by
        have ht := hk'.1
        simp [s, J', hk'.2] at ht
        tauto
      simpa [L] using hm
    obtain ⟨a', rfl⟩ := hr a (by simp [heq])
    obtain ⟨b', rfl⟩ := hr b (by simp [heq])
    have hs : s = insert (r a') (insert (r b') J) := by
      rw [← Finset.sdiff_union_of_subset hj, heq]
      simp
    exact (K_selfDual _).mp (show K s by rw [hs]; exact hin a' b' (fun e ↦ hab (congrArg r e)))
  have hh := excluded K_downward (swapped h) J' r (fun i ↦ K_of_card_lt (by simp [hd', hc'])) hd' he
  have h1 (i) : (insert (r i) J')ᶜ = (J ∪ L).erase (r i) := by ext; simp [J']
  have h2 (i) : ((J' ∪ L).erase (r i))ᶜ = insert (r i) J := by
    rw [hu]; ext; simp
  change D (safeLog (volume x p)) J r > 0
  dsimp only at hh
  unfold D
  have h3 : (J' ∪ L)ᶜ = J := by simp [hu]
  have h4 : J'ᶜ = J ∪ L := compl_compl _
  unfold L at h1 h2 h3 h4
  simp only [opposite, h1, h2, h3, h4] at hh
  linarith

end
end SmallBier
