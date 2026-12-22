module

public import RectangleBounds

/-! Moving a witness to the original pole and, when needed, to the appended arm. -/

@[expose] public section


namespace Vatter

open PowerSeries Set

theorem appliedGainCoeff_eq_filtered_diff {M : ℕ} (b l γ : ℝ) {Y : Word}
    (hY : Bounded M Y) (i : ℕ) : appliedGainCoeff M b l Y i =
      filteredCoeff b l γ (some (Y ++ [M])) i - filteredCoeff b l γ (some Y) i := by
  unfold appliedGainCoeff filteredCoeff filteredSeries
  rw [gain_eq_append M Y hY, mul_sub, map_sub, optionSeries_some, optionSeries_some]
  simp [mul_add]

theorem filteredCoeff_end_window {M v : ℕ} (hM : 2 ≤ M) (hv : M < v)
    {b : ℝ} (hb : b ∈ Icc 0 1) (l : ℝ) {Y : Word} (hY : Bounded M Y) :
    filteredCoeff b l (pathCorrection M b) (some (Y ++ [M])) v =
      backwardWindow (filteredCoeff b l (pathCorrection M b) (some Y)) M v := by
  unfold filteredCoeff
  rw [filtered_columns b l (bounded_snoc_max hY), map_add,
    coeff_filterResidual_tail hM hb hv, zero_add, map_sum, backwardWindow]
  apply Finset.sum_congr rfl
  intro d hd
  have h := Finset.mem_range.mp hd
  rw [lastPrefix_snoc_of_lt Y h, coeff_X_pow_mul', ite_eq_left (by omega)]

/-- Exact summation by parts for a terminal window of ordinary differences. -/
theorem filtered_window_parts {v e : ℕ} (hv : e + 1 < v) (b l γ : ℝ) (Y : Word) (w : ℕ → ℝ) :
    let A := filteredCoeff b l γ (some Y)
    (∑ s ∈ Finset.range (e + 1), w s * tiltedRank l Y (v - s)) =
      w 0 * A v + (∑ s ∈ Finset.range e, (w (s + 1) - b * w s) * A (v - (s + 1))) -
        b * w e * A (v - (e + 1)) := by
  let A := filteredCoeff b l γ (some Y)
  have hs (s : ℕ) (hs : s ∈ Finset.range (e + 1)) :
      tiltedRank l Y (v - s) = A (v - s) - b * A (v - (s + 1)) := by
    have h := Finset.mem_range.mp hs
    have he := filteredCoeff_succ_sub b l γ (some Y) (v - (s + 1))
    rw [ite_eq_right (by omega : v - (s + 1) ≠ 0), add_zero,
      show v - (s + 1) + 1 = v - s by omega] at he
    rw [tiltedRank_of_pos l Y (by omega), show v - s - 1 = v - (s + 1) by omega]
    exact he.symm
  have hsum : (∑ s ∈ Finset.range (e + 1), w s * tiltedRank l Y (v - s)) =
      (∑ s ∈ Finset.range (e + 1), w s * A (v - s)) -
        (∑ s ∈ Finset.range (e + 1), w s * (b * A (v - (s + 1)))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s h
    rw [hs s h, mul_sub]
  have hm : (∑ s ∈ Finset.range e, w (s + 1) * A (v - (s + 1))) -
      (∑ s ∈ Finset.range e, w s * (b * A (v - (s + 1)))) =
      ∑ s ∈ Finset.range e, (w (s + 1) - b * w s) * A (v - (s + 1)) := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, mul_left_comm]
  change _ = w 0 * A v + _ - b * w e * A (v - (e + 1))
  rw [hsum, Finset.sum_range_succ' (f := fun s => w s * A (v - s)),
    Finset.sum_range_succ (f := fun s => w s * (b * A (v - (s + 1)))), Nat.sub_zero, ← hm]
  ring

/-- A positive weighted window forces positivity on the arm or on the appended arm. -/
theorem positive_end_test_of_weightedWindow {M v e : ℕ} (hM : 2 ≤ M) (hv : M < v) (he : e + 1 ≤ M)
    {b l : ℝ} (hb : b ∈ Icc 0 1) {Y : Word} (hY : Bounded M Y)
    (hG : SmoothedOrder b l (pathCorrection M b) (some Y))
    (hfirst : 0 ≤ filteredCoeff b l (pathCorrection M b) (some Y) 1)
    (hprev : 0 < filteredCoeff b l (pathCorrection M b) (some Y) (v - (e + 1)))
    {w : ℕ → ℝ} (hw₀ : 0 ≤ w 0) (hwe : 0 ≤ w e) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ s < e, w (s + 1) - b * w s = c)
    (hpos : 0 < ∑ s ∈ Finset.range (e + 1), w s * tiltedRank l Y (v - s)) :
    0 < filteredCoeff b l (pathCorrection M b) (some Y) v ∨
      0 < filteredCoeff b l (pathCorrection M b) (some (Y ++ [M])) v := by
  let A := filteredCoeff b l (pathCorrection M b) (some Y)
  by_cases hA : 0 < A v
  · exact Or.inl hA
  right
  have hsum := filtered_window_parts (by omega : e + 1 < v) b l (pathCorrection M b) Y w
  have hmid : (∑ s ∈ Finset.range e, (w (s + 1) - b * w s) * A (v - (s + 1))) =
      c * ∑ s ∈ Finset.range e, A (v - (s + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [hw s (Finset.mem_range.mp hs)]
  change _ = w 0 * A v + _ - b * w e * A (v - (e + 1)) at hsum
  rw [hmid] at hsum
  have hprod : 0 < c * ∑ s ∈ Finset.range e, A (v - (s + 1)) := by
    linarith only [hpos, hsum, mul_nonpos_of_nonneg_of_nonpos hw₀ (le_of_not_gt hA),
      mul_nonneg (mul_nonneg hb.1 hwe) hprev.le]
  have hinner := pos_of_mul_pos_right hprod hc
  rw [filteredCoeff_end_window hM hv hb l hY, backwardWindow]
  change 0 < ∑ s ∈ Finset.range M, A (v - (s + 1))
  rw [show M = e + (M - e) by omega, Finset.sum_range_add]
  refine add_pos_of_pos_of_nonneg hinner (Finset.sum_nonneg ?_)
  intro s hs
  have hse := Finset.mem_range.mp hs
  by_cases hj : v - (e + s + 1) = 1
  · simpa only [hj] using hfirst
  · exact (filteredCoeff_pos_before hG (by omega) (by omega) hprev).le

end Vatter
