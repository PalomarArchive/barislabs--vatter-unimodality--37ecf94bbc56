module

public import BinaryFall

/-!
# Appendix B: the falling-rank inequality and its exact exceptions

The general maximum step inducts on total weight. The binary case was
classified using the largest last gap.
-/

@[expose] public section


namespace Vatter

open PowerSeries

/-- A host has the gap pattern of this exceptional row. -/
def HasFallGaps (X : Word) (row : FallRow) : Prop :=
  ∃ gs : List ℕ, X = gapHost gs ∧ gs.Perm row.gaps

/-- A row of Appendix B at its stated rank. -/
def HasFallRow (X : Word) (r : ℕ) (row : FallRow) : Prop :=
  HasFallGaps X row ∧ r = X.sum-row.offset

def FallException (X : Word) (r : ℕ) : Prop := ∃ row, HasFallRow X r row

def FallInequality (X : Word) (r : ℕ) : Prop :=
  2*(profile (some X) r - profile (some X) (r+1)) ≤ profile (some X) (r-1)

private theorem hostSeries_same_profile {H Y : Word} (h : hostSeries H = hostSeries Y) (i : ℕ) :
    profile (some H) i = profile (some Y) i := by
  simpa only [coeff_hostSeries] using congrArg (coeff (R := ℝ) i) h

private theorem hostSeries_same_sum {H Y : Word} (h : hostSeries H = hostSeries Y) :
    H.sum = Y.sum := by
  apply le_antisymm
  · apply (profile_pos_iff Y H.sum).mp
    rw [← hostSeries_same_profile h]
    exact (profile_pos_iff H H.sum).mpr le_rfl
  · apply (profile_pos_iff H Y.sum).mp
    rw [hostSeries_same_profile h]
    exact (profile_pos_iff Y Y.sum).mpr le_rfl

private theorem constant_series_transport {H Y : Word}
    (h : hostSeries H = hostSeries Y) (hc : ConstantProfile Y) : ConstantProfile H := by
  intro i
  rw [hostSeries_same_profile h, hostSeries_same_sum h]
  exact hc i

theorem HasFallGaps.series {X : Word} {row : FallRow} (h : HasFallGaps X row) :
    hostSeries X = hostSeries (gapHost row.gaps) := by
  obtain ⟨gs, rfl, hp⟩ := h
  exact gap_series_perm hp

theorem HasFallGaps.weight {X : Word} {row : FallRow} (h : HasFallGaps X row) :
    X.sum = (gapHost row.gaps).sum := hostSeries_same_sum h.series

theorem HasFallGaps.profile_eq {X : Word} {row : FallRow} (h : HasFallGaps X row) (i : ℕ) :
    profile (some X) i = (vectorEntry row.ordinary i : ℝ) := by
  rw [← coeff_hostSeries, h.series, row.ordinary_eq, coeff_vectorSeries]

theorem HasFallGaps.loss {X : Word} {row : FallRow} (h : HasFallGaps X row) (i : ℕ) :
    coeff i (fallSeries X) < 0 ↔ i = row.loss := by
  rw [fallSeries, h.series, ← fallSeries]
  exact row.rank_losing i

theorem HasFallGaps.shape {X : Word} {row : FallRow} (h : HasFallGaps X row) :
    FallShape (fallSeries X) X.sum row.loss := by
  rw [h.weight, show fallSeries X = fallSeries (gapHost row.gaps) by simp [fallSeries, h.series]]
  exact row.shape

private def FallHostClass (X : Word) : Prop :=
  FallNonneg (fallSeries X) ∨ ConstantProfile X ∨ ∃ row, HasFallGaps X row

private theorem class_binary {X : Word} (h : IsBinary X) : FallHostClass X := by
  obtain ⟨gs, hgs, rfl⟩ := exists_gapHost X h
  rcases binary_fall_class gs hgs with hnon | (⟨a, ha⟩ | h00) | ⟨row, hr⟩
  · exact Or.inl hnon
  · apply Or.inr (Or.inl _)
    apply constant_series_transport (gap_series_perm ha)
    simpa [gapHost] using unitHost_const a
  · apply Or.inr (Or.inl _)
    apply constant_series_transport (gap_series_perm h00)
    exact constantProfile_singleton 2
  · exact Or.inr (Or.inr ⟨row, gs, rfl, hr⟩)

private theorem class_shape {H : Word} (h : FallHostClass H) (hp : 0 < H.sum)
    (hn : ¬ FallNonneg (fallSeries H)) : ∃ s, FallShape (fallSeries H) H.sum s := by
  rcases h with hh | hc | ⟨row, hr⟩
  · exact (hn hh).elim
  · exact ⟨_, constant_shape hc hp⟩
  · exact ⟨row.loss, hr.shape⟩

private theorem class_constant_two {H : Word} (h : FallHostClass H) (hw : H.sum = 2)
    (hn : ¬ FallNonneg (fallSeries H)) : ConstantProfile H := by
  rcases h with hh | hc | ⟨row, hr⟩
  · exact (hn hh).elim
  · exact hc
  · have hh := hr.weight
    rw [hw, FallRow.weight] at hh
    cases row <;> simp at hh

private theorem join_high_of_classes (M : ℕ) (H Y : Word) (hM : 3 ≤ M)
    (hH : Bounded M H) (hY : Bounded M Y) (hpH : PositiveHost H) (hpY : PositiveHost Y)
    (hne : H ≠ []) (hcH : FallHostClass H) (hcY : FallHostClass Y) :
    FallNonneg (fallSeries (H ++ M :: Y)) := by
  by_cases hnH : FallNonneg (fallSeries H)
  · exact hnH.join_left (by omega) hH hY
  by_cases hnY : FallNonneg (fallSeries Y)
  · rw [fallSeries, hostSeries_swap_max M H Y hH hY, ← fallSeries]
    exact hnY.join_left (by omega) hY hH
  have hh := hpH.sum_pos hne
  obtain ⟨s, hs⟩ := class_shape hcH hh hnH
  by_cases hgood : 4 ≤ M ∨ H.sum ≠ 2
  · exact (hs.snoc_nonneg hM hh hH).join_via_gain (hs.gain_nonneg hM hh hH hgood) hH hY
  have hM3 : M = 3 := by omega
  have hH2 : H.sum = 2 := by
    by_contra! h
    exact hgood (Or.inr h)
  by_cases he : Y = []
  · subst Y
    exact hs.snoc_nonneg hM hh hH
  have hy := hpY.sum_pos he
  by_cases hY2 : Y.sum = 2
  · subst M
    exact fall_double_constant_two H Y (class_constant_two hcH hH2 hnH)
      (class_constant_two hcY hY2 hnY) hH2 hY2 hH hY
  · obtain ⟨u, hu⟩ := class_shape hcY hy hnY
    rw [fallSeries, hostSeries_swap_max M H Y hH hY, ← fallSeries]
    exact (hu.snoc_nonneg hM hy hY).join_via_gain
      (hu.gain_nonneg hM hy hY (Or.inr hY2)) hY hH

private theorem fall_host_class (X : Word) (hp : PositiveHost X) : FallHostClass X := by
  induction w : X.sum using Nat.strong_induction_on generalizing X with
  | ind w ih =>
      by_cases hc : ConstantProfile X
      · exact Or.inr (Or.inl hc)
      have hne : X ≠ [] := fun he => hc (he ▸ constantProfile_empty)
      by_cases hb : Bounded 2 X
      · apply class_binary
        intro a ha
        have h₁ := hp a ha
        have h₂ := hb a ha
        omega
      obtain ⟨M, hM⟩ := Option.ne_none_iff_exists'.mp (List.max?_eq_none_iff.not.mpr hne)
      obtain ⟨hm, hbound⟩ := List.max?_eq_some_iff.mp hM
      have hm3 : 3 ≤ M := by
        by_contra! h
        exact hb (fun a ha => (hbound a ha).trans (by omega))
      obtain ⟨H, Y, rfl⟩ := List.append_of_mem hm
      have hH : Bounded M H := fun a ha => hbound a (List.mem_append.mpr (Or.inl ha))
      have hY : Bounded M Y := fun a ha =>
        hbound a (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ha)))
      have hpH : PositiveHost H := fun a ha => hp a (List.mem_append.mpr (Or.inl ha))
      have hpY : PositiveHost Y := fun a ha =>
        hp a (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ha)))
      have hsum : (H++M::Y).sum = H.sum + M + Y.sum := by simp [List.sum_append]; omega
      have hcH := ih H.sum (by omega) H hpH rfl
      have hcY := ih Y.sum (by omega) Y hpY rfl
      apply Or.inl
      by_cases hneH : H = []
      · have hneY : Y ≠ [] := by
          intro he
          subst H Y
          exact hc (constantProfile_singleton M)
        rw [fallSeries, hostSeries_swap_max M H Y hH hY, ← fallSeries]
        exact join_high_of_classes M Y H hm3 hY hH hpY hpH hneY hcY hcH
      · exact join_high_of_classes M H Y hm3 hH hY hpH hpY hneH hcH hcY

theorem fallInequality_iff_coeff {X : Word} {r : ℕ} (hr : 1 ≤ r) :
    FallInequality X r ↔ 0 ≤ coeff (r+1) (fallSeries X) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n+1 := ⟨r-1, by omega⟩
  rw [FallInequality, Nat.add_sub_cancel, coeff_fallSeries, sub_nonneg]

/-- Appendix B, with a necessary and sufficient condition for failure. -/
theorem fall_iff_not_exception {X : Word} {r : ℕ} (hp : PositiveHost X)
    (hc : ¬ ConstantProfile X) (hr : 1 ≤ r) :
    FallInequality X r ↔ ¬ FallException X r := by
  rw [fallInequality_iff_coeff hr]
  constructor
  · intro h
    rintro ⟨row, hg, he⟩
    have hl : r+1 = row.loss := by
      unfold FallRow.loss
      rw [← hg.weight]
      omega
    exact (not_lt_of_ge h) ((hg.loss _).mpr hl)
  · intro h
    rcases fall_host_class X hp with hn | hconst | ⟨row, hg⟩
    · exact hn _
    · exact (hc hconst).elim
    · by_contra! hn
      have hl := (hg.loss _).mp hn
      unfold FallRow.loss at hl
      rw [← hg.weight] at hl
      exact h ⟨row, hg, by omega⟩

end Vatter
