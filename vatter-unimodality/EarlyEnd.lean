module

public import ColumnSweep

/-! End maxima give moving windows in both the geometric and ordinary tests. -/

@[expose] public section


namespace Vatter

open Set PowerSeries

theorem bounded_snoc_max {M : ℕ} {H : Word} (hH : Bounded M H) : Bounded M (H ++ [M]) := by
  intro a ha
  obtain h | h := List.mem_append.mp ha
  · exact hH a h
  · exact (List.mem_singleton.mp h).le

theorem pathCoeff_end_window {M i : ℕ} (hM : 3 ≤ M) {H : Word} (hH : Bounded M H)
    {b : ℝ} (hb : b ∈ Icc 0 1) (hi : M < i) :
    pathCoeff M b (some (H ++ [M])) i = backwardWindow (pathCoeff M b (some H)) M i := by
  rw [pathCoeff_columns (by omega) hb (bounded_snoc_max hH) hi, backwardWindow]
  apply Finset.sum_congr rfl
  intro d hd
  rw [lastPrefix_snoc_of_lt H (Finset.mem_range.mp hd)]

theorem early_decay_end {M i : ℕ} (hM : 3 ≤ M) {H : Word} (hH : Bounded M H)
    (hH₁ : 0 < H.sum) {b : ℝ} (hb : b ∈ Icc 0 1)
    (hG : SmoothedOrder b (pathRate b) (pathCorrection M b) (some H))
    (hi : 2 ≤ i) (hiP : i ≤ pathCut M b H + M) (hn : pathCoeff M b (some (H ++ [M])) i ≤ 0) :
    pathCoeff M b (some (H ++ [M])) (i + 1) ≤ pathCoeff M b (some (H ++ [M])) i := by
  by_cases hiM : i ≤ M
  · exact early_decay_through_ceiling hM hi hiM hH (by simp [Bounded]) hb hn
  have hiM' : M < i := lt_of_not_ge hiM
  rw [pathCoeff_end_window hM hH hb hiM'] at hn
  have hfirst := pathCoeff_one_nonneg hM hb hH₁
  have hnew := backwardWindow_incoming_nonpos (by omega) hiM' hfirst hG hn
  have hout : 0 ≤ pathCoeff M b (some H) (i - M) := by
    by_cases he : i - M = 1
    · rwa [he]
    · exact (pathCoeff_pos_through_cut hG (by omega : 2 ≤ i - M) (by omega)).le
  rw [pathCoeff_end_window hM hH hb (by omega), pathCoeff_end_window hM hH hb hiM',
    backwardWindow_step _ hiM'.le]
  linarith only [hnew, hout]

theorem no_geometric_failure_end {M : ℕ} (hM : 3 ≤ M) {H : Word} (hH : Bounded M H)
    (hH₁ : 0 < H.sum) {b : ℝ} (hb : b ∈ Icc 0 1)
    (hG : SmoothedOrder b (pathRate b) (pathCorrection M b) (some H)) :
    SmoothedOrder b (pathRate b) (pathCorrection M b) (some (H ++ [M])) := by
  intro i hi hn
  by_cases hiM : i ≤ M
  · exact (early_decay_through_ceiling hM hi hiM hH (by simp [Bounded]) hb hn).trans hn
  have hiM' : M < i := lt_of_not_ge hiM
  change pathCoeff M b (some (H ++ [M])) i ≤ 0 at hn
  rw [pathCoeff_end_window hM hH hb hiM'] at hn
  change pathCoeff M b (some (H ++ [M])) (i + 1) ≤ 0
  rw [pathCoeff_end_window hM hH hb (by omega)]
  exact backwardWindow_nonpos_step (by omega) hiM' (pathCoeff_one_nonneg hM hb hH₁) hG hn

private theorem profile_end_window {M i : ℕ} (hM : 0 < M) {H : Word} (hH : Bounded M H)
    (hi : M ≤ i) : profile (some (H ++ [M])) i = backwardWindow (profile (some H)) M i := by
  rw [← coeff_hostSeries, hostSeries_recurrence _ (bounded_snoc_max hH), map_add, map_sum,
    coeff_one, ite_eq_right (by omega), zero_add, backwardWindow]
  apply Finset.sum_congr rfl
  intro d hd
  have h := Finset.mem_range.mp hd
  rw [coeff_X_pow_mul', ite_eq_left (by omega), lastPrefix_snoc_of_lt H h, coeff_optionSeries]

/-- The terminal maximum sums the previous M ordinary differences at any rate. -/
theorem ordinary_end_diff_window {M i : ℕ} (hM : 0 < M) {H : Word} (hH : Bounded M H)
    (hi : M < i) (l : ℝ) :
    profile (some (H ++ [M])) i - l * profile (some (H ++ [M])) (i - 1) =
      backwardWindow (fun j => profile (some H) j - l * profile (some H) (j - 1)) M i := by
  rw [profile_end_window hM hH hi.le, profile_end_window hM hH (by omega : M ≤ i - 1)]
  unfold backwardWindow
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [show i - 1 - (d + 1) = i - (d + 1) - 1 by omega]

theorem no_ordinary_failure_end {M k : ℕ} (hM : 3 ≤ M) {H : Word} (hH : Bounded M H)
    (hH₁ : 0 < H.sum) (hO : OrdinaryCondition H) : ¬ OrdinaryFailure (H ++ [M]) k := by
  intro h
  have hk := h.rank_ge_two
  by_cases hkM : k ≤ M
  · have hf := h.to_filter (M := M)
    exact hf.increase.not_ge (early_decay_through_ceiling hM hk hkM hH
      (by simp [Bounded]) ⟨le_rfl, zero_le_one⟩ hf.nonpos)
  have hkM' : M < k := lt_of_not_ge hkM
  let l := ordinaryRatio (H ++ [M]) k
  let A := fun j => profile (some H) j - l * profile (some H) (j - 1)
  have hfirst : 0 ≤ A 1 := by
    unfold A
    rw [Nat.sub_self, profile_zero, profile_one hH₁, mul_one, sub_nonneg]
    exact h.ratio_bounds.2
  have hstep (j : ℕ) (hj : 2 ≤ j) (hn : A j ≤ 0) : A (j + 1) ≤ 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [A, Nat.succ_sub_one, sub_nonpos] at hn ⊢
    exact ordinary_step_at_most_one hO h.ratio_bounds.2 n hn
  have heq : backwardWindow A M k = 0 := by
    rw [← ordinary_end_diff_window (by omega) hH hkM']
    unfold l ordinaryRatio
    rw [div_mul_cancel₀ _ (h.rank_pos.trans_le h.nonincrease).ne', sub_self]
  have hnext := backwardWindow_nonpos_step (by omega) hkM' hfirst hstep heq.le
  rw [← ordinary_end_diff_window (by omega) hH (by omega : M < k + 1), Nat.add_sub_cancel,
    sub_nonpos] at hnext
  exact h.next_above_ratio.not_ge hnext

theorem hostSeries_max_swap {M : ℕ} {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y) :
    hostSeries (H ++ M :: Y) = hostSeries (Y ++ M :: H) := by
  rw [maximum_split M H Y hH hY, maximum_split_other M Y H hY hH]

theorem profile_max_swap {M : ℕ} {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y) (i : ℕ) :
    profile (some (H ++ M :: Y)) i = profile (some (Y ++ M :: H)) i := by
  rw [← coeff_hostSeries, ← coeff_hostSeries, hostSeries_max_swap hH hY]

theorem pathCoeff_max_swap {M : ℕ} {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y) (b : ℝ)
    (i : ℕ) : pathCoeff M b (some (H ++ M :: Y)) i = pathCoeff M b (some (Y ++ M :: H)) i := by
  simp only [pathCoeff, filteredCoeff, filteredSeries, optionSeries_some, hostSeries_max_swap hH hY]

end Vatter
