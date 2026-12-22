module

public import FallJoin

/-!
# Binary falling ranks

Induction on the gap list uses a largest last gap. The only transition
table is on the fixed losing parents when that gap has length at most one.
-/

@[expose] public section


namespace Vatter

/-- The binary filtered profile is nonnegative, constant on support,
    or comes from one of the exceptional gap patterns. -/
def BinaryFallClass (gs : List ℕ) : Prop :=
  FallNonneg (fallSeries (gapHost gs)) ∨
    ((∃ a, gs.Perm [a]) ∨ gs.Perm [0,0]) ∨
    ∃ row : FallRow, gs.Perm row.gaps

theorem BinaryFallClass.perm {a b : List ℕ} (h : BinaryFallClass a) (hp : a.Perm b) :
    BinaryFallClass b := by
  rcases h with h | (⟨c, hc⟩ | hc) | ⟨row, hr⟩
  · exact Or.inl (fallSeries_gap_perm hp ▸ h)
  · exact Or.inr (Or.inl (Or.inl ⟨c, hp.symm.trans hc⟩))
  · exact Or.inr (Or.inl (Or.inr (hp.symm.trans hc)))
  · exact Or.inr (Or.inr ⟨row, hp.symm.trans hr⟩)

theorem exists_largest_last (gs : List ℕ) (h : gs ≠ []) :
    ∃ (ts : List ℕ) (g : ℕ), gs.Perm (ts++[g]) ∧ (∀ a ∈ ts, a ≤ g) := by
  induction gs with
  | nil => contradiction
  | cons a gs ih =>
      by_cases hg : gs = []
      · subst gs
        exact ⟨[], a, List.Perm.refl _, by simp⟩
      obtain ⟨ts, g, hp, hall⟩ := ih hg
      by_cases ha : g ≤ a
      · refine ⟨ts++[g], a, (hp.cons a).trans (List.perm_append_singleton _ _).symm, ?_⟩
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact (hall b hb).trans ha
        · rwa [List.mem_singleton.mp hb]
      · refine ⟨a::ts, g, hp.cons a, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_of_not_ge ha
        · exact hall b hb

private theorem binaryFall_pair (a g : ℕ) (h : a ≤ g) : BinaryFallClass [a,g] := by
  cases a with
  | zero =>
      cases g with
      | zero => exact Or.inr (Or.inl (Or.inr (.refl _)))
      | succ g =>
          cases g with
          | zero => exact Or.inr (Or.inr ⟨.zeroOne, .refl _⟩)
          | succ k =>
              apply Or.inl
              rw [zero_large_filtered k]
              apply vector_nonnegative
              intro x hx
              simp at hx
              omega
  | succ a =>
      cases a with
      | zero =>
          by_cases hg : g = 1
          · subst g
            exact Or.inr (Or.inr ⟨.oneOne, .refl _⟩)
          · obtain ⟨k, rfl⟩ : ∃ k, g = k+2 := ⟨g-2, by omega⟩
            exact Or.inr (Or.inr ⟨.oneLarge k, .refl _⟩)
      | succ k =>
          apply Or.inl
          have hh := constant_shape (unitHost_const (k+1+1)) (by rw [unitHost_sum]; omega)
          have hj := hh.binary_join_long (g := g) (unitHost_binary _) (by rw [unitHost_sum]; omega)
            (by omega)
          simpa only [gapHost_cons_cons, show gapHost [g] = unitHost g by simp [gapHost]]
            using hj

private theorem binaryFall_parent00 (g : ℕ) : BinaryFallClass [0,0,g] := by
  cases g with
  | zero =>
      apply Or.inl
      rw [zero_triple_filtered]
      exact vector_nonnegative _ (by decide)
  | succ g =>
      cases g with
      | zero => exact Or.inr (Or.inr ⟨.zeroZeroOne, .refl _⟩)
      | succ k =>
          apply Or.inl
          have hb : IsBinary [2] := by simp [IsBinary]
          have h := constant_shape (constantProfile_singleton 2) (by decide)
          have hh := h.binary_join_long (g := k+1+1) hb (by decide) (by omega)
          simpa [gapHost, unitHost] using hh

private theorem binaryFall_row_step (row : FallRow) (g : ℕ)
    (hbound : ∀ a ∈ row.gaps, a ≤ g) : BinaryFallClass (row.gaps++[g]) := by
  by_cases hg : 2 ≤ g
  · apply Or.inl
    have hnon : row.gaps ≠ [] := by cases row <;> simp [FallRow.gaps]
    rw [gapHost_snoc _ _ hnon]
    exact row.shape.binary_join_long (gapHost_binary _) (by
      cases row <;> simp [FallRow.weight]) hg
  have h1 : 1 ∈ row.gaps := by cases row <;> simp [FallRow.gaps]
  have hg' : g = 1 := by have := hbound 1 h1; omega
  subst g
  cases row with
  | zeroOne => exact Or.inr (Or.inr ⟨.zeroOneOne, .refl _⟩)
  | oneOne => exact Or.inr (Or.inr ⟨.oneOneOne, .refl _⟩)
  | oneLarge k =>
      have h := hbound (k+2) (by simp [FallRow.gaps])
      omega
  | zeroZeroOne =>
      apply Or.inl
      change FallNonneg (fallSeries (gapHost [0,0,1,1]))
      rw [zero_zero_one_one_filtered]
      exact vector_nonnegative _ (by decide)
  | zeroOneOne => exact Or.inr (Or.inr ⟨.zeroOneOneOne, .refl _⟩)
  | oneOneOne => exact Or.inr (Or.inr ⟨.oneOneOneOne, .refl _⟩)
  | zeroOneOneOne =>
      apply Or.inl
      change FallNonneg (fallSeries (gapHost [0,1,1,1,1]))
      rw [zero_four_ones_filtered]
      exact vector_nonnegative _ (by decide)
  | oneOneOneOne =>
      apply Or.inl
      change FallNonneg (fallSeries (gapHost [1,1,1,1,1]))
      rw [five_ones_filtered]
      exact vector_nonnegative _ (by decide)

/-- The largest-last binary classification used in Appendix B. -/
theorem binary_fall_class (gs : List ℕ) (h : gs ≠ []) : BinaryFallClass gs := by
  induction n : gs.length using Nat.strong_induction_on generalizing gs with
  | ind n ih =>
      obtain ⟨ts, g, hp, hmax⟩ := exists_largest_last gs h
      apply BinaryFallClass.perm (hp := hp.symm)
      by_cases ht : ts = []
      · subst ts
        exact Or.inr (Or.inl (Or.inl ⟨g, .refl _⟩))
      have hl := hp.length_eq
      simp only [List.length_append, List.length_singleton] at hl
      have hp' := ih ts.length (by omega) ts ht rfl
      rcases hp' with hnon | (⟨a, ha⟩ | ha) | ⟨row, hr⟩
      · apply Or.inl
        rw [gapHost_snoc _ _ ht]
        exact hnon.join_left (by decide) (gapHost_binary ts).bounded (unitHost_binary g).bounded
      · have hm : a ≤ g := hmax a (ha.mem_iff.mpr (by simp))
        exact (binaryFall_pair a g hm).perm (ha.symm.append_right [g])
      · exact (binaryFall_parent00 g).perm (ha.symm.append_right [g])
      · have hm : ∀ a ∈ row.gaps, a ≤ g := fun a h => hmax a (hr.mem_iff.mpr h)
        exact (binaryFall_row_step row g hm).perm (hr.symm.append_right [g])

end Vatter
