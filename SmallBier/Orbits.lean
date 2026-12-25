module

public import SmallBier.Planes

/-!
# Orbit witnesses and the six middle sets

The permutations below transport only the sets needed for averaging.
For each permutation the kernel checks both inverse identities and that it
permutes the twelve lines. No transitivity theorem about affine groups is needed.
-/

@[expose] public section

namespace SmallBier

/-- The automorphisms of the plane preserve the property of containing a line. -/
def G : Subgroup (Equiv.Perm V) where
  carrier := {g | ∀ s : Finset V, isLine (s.map g.toEmbedding) = isLine s}
  one_mem' := by
    intro s
    change isLine (s.map (Function.Embedding.refl V)) = _
    rw [Finset.map_refl]
  mul_mem' := by
    intro g h hg hh s
    change isLine (s.map (h.toEmbedding.trans g.toEmbedding)) = _
    rw [← Finset.map_map, hg, hh]
  inv_mem' := by
    intro g hg s
    have h := hg (s.map g.symm.toEmbedding)
    rw [Finset.map_map] at h
    have hp : g.symm.toEmbedding.trans g.toEmbedding = Function.Embedding.refl V :=
      Function.Embedding.ext fun i ↦ g.apply_symm_apply i
    rw [hp, Finset.map_refl] at h
    exact h.symm

def act (g : G) (s : Finset V) := s.map g.val.toEmbedding

def SameOrbit (s t : Finset V) := ∃ g : G, act g s = t

theorem isLine_map (g : G) (s : Finset V) : isLine (s.map g.val.toEmbedding) = isLine s :=
  g.property s

private theorem perm_mem (g : Equiv.Perm V)
    (hg : lines.image (fun s ↦ s.map g.toEmbedding) = lines) : g ∈ G := by
  intro s
  unfold isLine
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨l, hl, hs⟩
    rw [← hg] at hl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨k, hk, Finset.map_subset_map.mp hs⟩
  · rintro ⟨l, hl, hs⟩
    refine ⟨l.map g.toEmbedding, ?_, Finset.map_subset_map.mpr hs⟩
    rw [← hg]
    exact Finset.mem_image_of_mem _ hl

def z : V := 0
def P (t : Bool) : Finset V := if t then {1,3,4,5} else {1,2,3,6}
def Q (t : Bool) : Finset V := if t then {2,6,7,8} else {4,5,7,8}
def T : Finset V := {0,1,3}
def W (t : Bool) : Finset V := if t then {2,6,8} else {4,5,7}
def u (t : Bool) : Fin 3 ↪ V where
  toFun := if t then ![4,5,7] else ![2,6,8]
  inj' := by cases t <;> exact fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

theorem insert_z_P : ∀ t, insert z (P t) = (Q t)ᶜ := by decide
theorem insert_z_Q : ∀ t, insert z (Q t) = (P t)ᶜ := by decide

private def a0 : Equiv.Perm V where
  toFun := ![0, 5, 7, 4, 6, 2, 8, 1, 3]
  invFun := ![0, 7, 5, 8, 3, 1, 4, 2, 6]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a0_mem : a0 ∈ G := perm_mem a0 (by decide +kernel)

private def a1 : Equiv.Perm V where
  toFun := ![0, 2, 1, 6, 8, 7, 3, 5, 4]
  invFun := ![0, 2, 1, 6, 8, 7, 3, 5, 4]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a1_mem : a1 ∈ G := perm_mem a1 (by decide +kernel)

private def a2 : Equiv.Perm V where
  toFun := ![4, 7, 1, 5, 8, 2, 3, 6, 0]
  invFun := ![8, 2, 5, 6, 0, 3, 7, 1, 4]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a2_mem : a2 ∈ G := perm_mem a2 (by decide +kernel)

private def a3 : Equiv.Perm V where
  toFun := ![8, 2, 5, 6, 0, 3, 7, 1, 4]
  invFun := ![4, 7, 1, 5, 8, 2, 3, 6, 0]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a3_mem : a3 ∈ G := perm_mem a3 (by decide +kernel)

private def a4 : Equiv.Perm V where
  toFun := ![1, 3, 8, 2, 4, 6, 0, 5, 7]
  invFun := ![6, 0, 3, 1, 4, 7, 5, 8, 2]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a4_mem : a4 ∈ G := perm_mem a4 (by decide +kernel)

private def a5 : Equiv.Perm V where
  toFun := ![7, 0, 5, 8, 1, 3, 6, 2, 4]
  invFun := ![1, 4, 7, 5, 8, 2, 6, 0, 3]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a5_mem : a5 ∈ G := perm_mem a5 (by decide +kernel)

private def a6 : Equiv.Perm V where
  toFun := ![2, 8, 5, 0, 6, 3, 1, 7, 4]
  invFun := ![3, 6, 0, 5, 8, 2, 4, 7, 1]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a6_mem : a6 ∈ G := perm_mem a6 (by decide +kernel)

private def a7 : Equiv.Perm V where
  toFun := ![4, 1, 7, 5, 2, 8, 3, 0, 6]
  invFun := ![7, 1, 4, 6, 0, 3, 8, 2, 5]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a7_mem : a7 ∈ G := perm_mem a7 (by decide +kernel)

private def a8 : Equiv.Perm V where
  toFun := ![2, 1, 0, 3, 5, 4, 7, 6, 8]
  invFun := ![2, 1, 0, 3, 5, 4, 7, 6, 8]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a8_mem : a8 ∈ G := perm_mem a8 (by decide +kernel)

private def a9 : Equiv.Perm V where
  toFun := ![8, 7, 6, 0, 2, 1, 4, 3, 5]
  invFun := ![3, 5, 4, 7, 6, 8, 2, 1, 0]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a9_mem : a9 ∈ G := perm_mem a9 (by decide +kernel)

private def a10 : Equiv.Perm V where
  toFun := ![1, 5, 6, 4, 8, 0, 7, 2, 3]
  invFun := ![5, 0, 7, 8, 3, 1, 2, 6, 4]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a10_mem : a10 ∈ G := perm_mem a10 (by decide +kernel)

private def a11 : Equiv.Perm V where
  toFun := ![8, 0, 4, 2, 3, 7, 5, 6, 1]
  invFun := ![1, 8, 3, 4, 2, 6, 7, 5, 0]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a11_mem : a11 ∈ G := perm_mem a11 (by decide +kernel)

private def a12 : Equiv.Perm V where
  toFun := ![6, 2, 4, 1, 3, 8, 5, 7, 0]
  invFun := ![8, 3, 1, 4, 2, 6, 0, 7, 5]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a12_mem : a12 ∈ G := perm_mem a12 (by decide +kernel)

private def a13 : Equiv.Perm V where
  toFun := ![4, 5, 3, 1, 2, 0, 7, 8, 6]
  invFun := ![5, 3, 4, 2, 0, 1, 8, 6, 7]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem a13_mem : a13 ∈ G := perm_mem a13 (by decide +kernel)

theorem samePQ : ∀ t, SameOrbit (P t) (Q t) := by
  intro t; cases t
  · exact ⟨⟨a0, a0_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a1, a1_mem⟩, by decide +kernel⟩

theorem sameTW : ∀ t, SameOrbit T (W t) := by
  intro t; cases t
  · exact ⟨⟨a2, a2_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a3, a3_mem⟩, by decide +kernel⟩

theorem sameTr : ∀ t i, SameOrbit (insert (u t i) T) (P (!t)) := by
  intro t i; cases t <;> fin_cases i
  · exact ⟨⟨a13, a13_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a7, a7_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a10, a10_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a12, a12_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a4, a4_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a8, a8_mem⟩, by decide +kernel⟩

theorem sameWr : ∀ t i, SameOrbit (insert (u t i) (W t)) (P t) := by
  intro t i; cases t <;> fin_cases i
  · exact ⟨⟨a9, a9_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a5, a5_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a0, a0_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a11, a11_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a6, a6_mem⟩, by decide +kernel⟩
  · exact ⟨⟨a1, a1_mem⟩, by decide +kernel⟩

/-- The seven fixed labels. The two flags interchange the planes and select the opposite test. -/
def J (g h : G) (t swap comp : Bool) :=
  let X := act g (if comp then Q t else P t)
  let Y := act h (if comp then W t else T)
  if swap then Y.disjSum X else X.disjSum Y

private def J₀ (t swap comp : Bool) : Finset E :=
  let X := if comp then Q t else P t
  let Y := if comp then W t else T
  if swap then Y.disjSum X else X.disjSum Y

def L₀ (t swap : Bool) : Fin 4 → E :=
  Fin.cases (if swap then Sum.inr z else Sum.inl z)
    (fun i ↦ if swap then Sum.inl (u t i) else Sum.inr (u t i))

def move (g h : G) (swap : Bool) : Equiv.Perm E :=
  if swap then h.val.sumCongr g.val else g.val.sumCongr h.val

/-- The remaining four labels, one from the first plane and three from the second before swapping. -/
def L (g h : G) (t swap : Bool) : Fin 4 ↪ E where
  toFun i := move g h swap (L₀ t swap i)
  inj' := (move g h swap).injective.comp (by
    have : ∀ t s i j, L₀ t s i = L₀ t s j → i = j := by decide +kernel
    exact fun i j ↦ this t swap i j)

theorem L_zero (g h : G) (t swap : Bool) :
    L g h t swap 0 = if swap then Sum.inr (g.val z) else Sum.inl (g.val z) := by
  cases swap <;> rfl

theorem L_succ (g h : G) (t swap : Bool) (i : Fin 3) :
    L g h t swap i.succ =
      if swap then Sum.inl (h.val (u t i)) else Sum.inr (h.val (u t i)) := by
  cases swap <;> rfl

private theorem J_map (g h : G) (t swap comp : Bool) :
    J g h t swap comp = (J₀ t swap comp).map (move g h swap).toEmbedding := by
  ext x
  cases x <;> cases swap <;> simp [J, J₀, move, act, Finset.mem_map_equiv]

private theorem map_compl {α : Type} [Fintype α] [DecidableEq α] (e : Equiv.Perm α) (s : Finset α) :
    sᶜ.map e.toEmbedding = (s.map e.toEmbedding)ᶜ := by ext; simp [Finset.mem_map_equiv]

private theorem K_map (g h : G) (s : Finset E) :
    K (s.map (g.val.sumCongr h.val).toEmbedding) ↔ K s := by
  have hl : (s.map (g.val.sumCongr h.val).toEmbedding).toLeft = s.toLeft.map g.val.toEmbedding := by
    ext; simp [Finset.mem_map_equiv]
  have hr : (s.map (g.val.sumCongr h.val).toEmbedding).toRight = s.toRight.map h.val.toEmbedding := by
    ext; simp [Finset.mem_map_equiv]
  simp only [K, Finset.card_map, hl, hr, ← map_compl, isLine_map]

theorem card_J (g h : G) (t swap comp : Bool) : (J g h t swap comp).card = 7 := by
  rw [J_map, Finset.card_map]
  exact (by decide +kernel : ∀ a b c, (J₀ a b c).card = 7) t swap comp

theorem L_notMem_J (g h : G) (t swap comp : Bool) (i : Fin 4) :
    L g h t swap i ∉ J g h t swap comp := by
  rw [J_map]
  change (move g h swap).toEmbedding (L₀ t swap i) ∉ _
  rw [Finset.mem_map']
  exact (by decide +kernel : ∀ a b c i, L₀ a b i ∉ J₀ a b c) t swap comp i

theorem K_pair (g h : G) (t swap comp : Bool) (i j : Fin 4) (hij : i ≠ j) :
    K (insert (L g h t swap i) (insert (L g h t swap j) (J g h t swap comp))) ↔ swap ≠ comp := by
  rw [J_map]
  let e := (move g h swap).toEmbedding
  change K (insert (e (L₀ t swap i)) (insert (e (L₀ t swap j)) _)) ↔ _
  rw [← Finset.map_insert, ← Finset.map_insert]
  have H : ∀ a b c i j, i ≠ j →
      (K (insert (L₀ a b i) (insert (L₀ a b j) (J₀ a b c))) ↔ b ≠ c) := by decide +kernel
  cases swap
  · exact (K_map g h _).trans (H t false comp i j hij)
  · exact (K_map h g _).trans (H t true comp i j hij)

theorem partition (g h : G) (t swap comp : Bool) :
    J g h t swap comp ∪ Finset.univ.image (L g h t swap) = (J g h t swap (!comp))ᶜ := by
  have h₀ : ∀ a b c, J₀ a b c ∪ Finset.univ.image (L₀ a b) = (J₀ a b (!c))ᶜ :=
    by decide +kernel
  have he : Finset.univ.image (L g h t swap) =
      (Finset.univ.image (L₀ t swap)).map (move g h swap).toEmbedding := by
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  rw [J_map, J_map, he, ← Finset.map_union, h₀, map_compl]

end SmallBier
