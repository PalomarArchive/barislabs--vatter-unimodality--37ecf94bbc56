module

public import FilterPath

/-! Cancellation of the correction, and the maximum, column and append identities. -/

@[expose] public section


namespace Vatter

open PowerSeries Set VatterSigns

noncomputable section

@[simp] theorem coeff_kernel_zero (M : ℕ) : coeff 0 (kernel M) = -1 := by
  simp [kernel]

theorem coeff_kernel_succ (M n : ℕ) :
    coeff (n + 1) (kernel M) = if n < M then 1 else 0 := by
  simp [kernel, coeff_X_pow]

/-- The residual factors into the usual filter and the correction numerator. -/
theorem filterResidual_eq (M : ℕ) (b l : ℝ) :
    filterResidual M b l = smoothFactor b l * (1 - C (pathCorrection M b) * kernel M) := by
  unfold filterResidual correctionSeries smoothFactor
  rw [mul_assoc]

/-- The correction series is a polynomial; the formula includes the zero pole. -/
theorem coeff_correctionSeries {M : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1) (n : ℕ) :
    coeff n (correctionSeries M b) = b ^ n * bracket b (M - n) / (bracket b M - b ^ M) := by
  let den := bracket b M - b ^ M
  let G : PowerSeries ℝ := mk fun i => b ^ i * bracket b (M - i) / den
  have hd : den ≠ 0 := (path_den_pos hM hb).ne'
  have hG : tiltFactor b * G = 1 - C (pathCorrection M b) * kernel M := by
    ext i
    cases i with
    | zero =>
        simp only [coeff_tilt_zero, G, coeff_mk, pow_zero, Nat.sub_zero, one_mul, map_sub,
          coeff_zero_one, coeff_C_mul, coeff_kernel_zero, mul_neg, sub_neg_eq_add, mul_one]
        change bracket b M / den = 1 + b ^ M / den
        field_simp; simp [den]
    | succ i =>
        simp only [coeff_tilt_succ, G, coeff_mk, map_sub, coeff_one, Nat.succ_ne_zero,
          ite_false, coeff_C_mul, coeff_kernel_succ, zero_sub]
        by_cases hi : i < M
        · rw [ite_eq_left hi, mul_one, show M - i = (M - (i + 1)) + 1 by omega, bracket_succ]
          change b ^ (i + 1) * bracket b (M - (i + 1)) / den -
            b * (b ^ i * (bracket b (M - (i + 1)) + b ^ (M - (i + 1))) / den) = -(b ^ M / den)
          have hp : b ^ (i + 1) * b ^ (M - (i + 1)) = b ^ M := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : i + 1 ≤ M)]
          rw [← hp, pow_succ b i]
          field_simp; ring
        · simp [hi, show M - i = 0 by omega, show M - (i + 1) = 0 by omega,
            bracket, prefixSum]
  have heq : correctionSeries M b = G := by
    rw [correctionSeries, ← hG, ← mul_assoc, mul_comm (geomSeries b), tilt_geomSeries, one_mul]
  rw [heq]
  exact coeff_mk _ _

theorem coeff_correctionSeries_nonneg {M : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    (n : ℕ) : 0 ≤ coeff n (correctionSeries M b) := by
  rw [coeff_correctionSeries hM hb]
  refine div_nonneg (mul_nonneg (pow_nonneg hb.1 _) ?_) (path_den_pos hM hb).le
  rw [bracket_eq_sum]
  exact Finset.sum_nonneg fun i _ => pow_nonneg hb.1 i

theorem coeff_correctionSeries_tail {M : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {n : ℕ} (hn : M ≤ n) : coeff n (correctionSeries M b) = 0 := by
  simp [coeff_correctionSeries hM hb, Nat.sub_eq_zero_of_le hn, bracket, prefixSum]

theorem correctionSeries_zero {M : ℕ} (hM : 0 < M) : correctionSeries M 0 = 1 := by
  simp [correctionSeries, pathCorrection_zero hM]

private theorem inverse_sum_scale {b : ℝ} (hb : b ≠ 0) (M : ℕ) :
    b ^ M * (∑ d ∈ Finset.range M, (1 / b) ^ (d + 1)) = bracket b M := by
  rw [Finset.mul_sum, bracket_eq_sum, ← Finset.sum_range_reflect (fun d => b ^ d)]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Finset.mem_range.mp hd
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hb), ← pow_add]
  congr 1
  omega

/-- At a positive pole the correction is the reciprocal of the evaluated kernel. -/
theorem pathCorrection_eval_kernel {M : ℕ} (hM : 2 ≤ M) {b : ℝ}
    (hb : b ∈ Ioc 0 1) :
    pathCorrection M b * ((∑ d ∈ Finset.range M, (1 / b) ^ (d + 1)) - 1) = 1 := by
  have hd := (path_den_pos hM ⟨hb.1.le, hb.2⟩).ne'
  rw [pathCorrection, div_mul_eq_mul_div, mul_sub, inverse_sum_scale hb.1.ne', mul_one,
    div_self hd]

/-- The positive-pole coefficient formula for `G`, with exponents counted from degree `n`. -/
theorem coeff_correctionSeries_inverse {M n : ℕ} (hM : 2 ≤ M) (hn : n ≤ M) {b : ℝ}
    (hb : b ∈ Ioc 0 1) :
    coeff n (correctionSeries M b) =
      pathCorrection M b * ∑ d ∈ Finset.range (M - n), (1 / b) ^ (d + 1) := by
  rw [coeff_correctionSeries hM ⟨hb.1.le, hb.2⟩, pathCorrection,
    ← inverse_sum_scale hb.1.ne' (M - n), ← mul_assoc, ← pow_add, Nat.add_sub_of_le hn,
    div_mul_eq_mul_div]

theorem coeff_filterResidual_tail {M : ℕ} (hM : 2 ≤ M) {b l : ℝ} (hb : b ∈ Icc 0 1)
    {n : ℕ} (hn : M < n) : coeff n (filterResidual M b l) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
      rw [filterResidual, coeff_tilt_succ, coeff_correctionSeries_tail hM hb (by omega),
        coeff_correctionSeries_tail hM hb (by omega), mul_zero, sub_zero]

/-- The filtered gain splits into the residual and the corrected host term. -/
theorem filter_gain (M : ℕ) (b l : ℝ) (H : Word) :
    smoothFactor b l * gain M H =
      filterResidual M b l + kernel M * filteredSeries b l (pathCorrection M b) (some H) := by
  rw [filterResidual_eq, filteredSeries, optionSeries_some, gain]
  ring

/-- Split at a maximum, placing the gain on the right arm. -/
theorem filtered_maximum_split {M : ℕ} (b l : ℝ) {H Y : Word}
    (hH : Bounded M H) (hY : Bounded M Y) :
    filteredSeries b l (pathCorrection M b) (some (H ++ M :: Y)) =
      filteredSeries b l (pathCorrection M b) (some H) * gain M Y +
        filterResidual M b l * hostSeries Y := by
  simp only [filteredSeries, optionSeries_some]
  rw [maximum_split M H Y hH hY, filterResidual_eq]
  unfold gain
  ring

/-- The corrected column recurrence, including the low-rank polynomial residual. -/
theorem filtered_columns {M : ℕ} (b l : ℝ) {T : Word} (hT : Bounded M T) :
    filteredSeries b l (pathCorrection M b) (some T) = filterResidual M b l +
      ∑ d ∈ Finset.range M,
        X ^ (d + 1) * filteredSeries b l (pathCorrection M b) (lastPrefix d T) := by
  simp only [filteredSeries, optionSeries_some]
  rw [hostSeries_recurrence T hT, filterResidual_eq, kernel]
  have distribute (u v : PowerSeries ℝ) :
      u * (smoothFactor b l * (v + C (pathCorrection M b))) =
        smoothFactor b l * (u * v) + smoothFactor b l * C (pathCorrection M b) * u := by ring
  simp only [distribute, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Above the ceiling the residual vanishes from the column recurrence. -/
theorem pathCoeff_columns {M i : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {T : Word} (hT : Bounded M T) (hi : M < i) :
    pathCoeff M b (some T) i =
      ∑ d ∈ Finset.range M, pathCoeff M b (lastPrefix d T) (i - (d + 1)) := by
  unfold pathCoeff filteredCoeff
  rw [filtered_columns b (pathRate b) hT, map_add, coeff_filterResidual_tail hM hb hi,
    zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [coeff_X_pow_mul', ite_eq_left (by have := Finset.mem_range.mp hd; omega)]

private theorem hostSeries_snoc_diff (T : Word) (u : ℕ) :
    hostSeries (T ++ [u]) - hostSeries T =
      ∑ d ∈ Finset.range u, X ^ (d + 1) * (hostSeries T - optionSeries (lastPrefix d T)) := by
  let M := (T ++ [u]).sum
  have hu : u ≤ M := by simp [M]
  have hTu : Bounded M (T ++ [u]) := fun _ ha => List.le_sum_of_mem ha
  have hT : Bounded M T := hTu.of_prefix ⟨[u], rfl⟩
  rw [hostSeries_recurrence _ hTu]
  nth_rw 1 [hostSeries_recurrence _ hT]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [← Finset.sum_subset (Finset.range_mono hu)]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [lastPrefix_snoc_of_lt T (Finset.mem_range.mp hd), optionSeries_some]
  · intro d _ hd
    have hdu : ¬d < u := by simpa using hd
    have hnone : lastPrefix d [u] = none :=
      (lastPrefix_none_iff _ _).mpr (by simpa [Bounded] using not_lt.mp hdu)
    simp [lastPrefix_append, hnone]

/-- Arbitrary append identity; the constant correction is the same in every difference. -/
theorem filtered_append_diff (b l γ : ℝ) (T : Word) (u : ℕ) :
    filteredSeries b l γ (some (T ++ [u])) - filteredSeries b l γ (some T) =
      ∑ d ∈ Finset.range u, X ^ (d + 1) *
        (filteredSeries b l γ (some T) - filteredSeries b l γ (lastPrefix d T)) := by
  simp only [filteredSeries, optionSeries_some, ← mul_sub, add_sub_add_right_eq_sub]
  rw [hostSeries_snoc_diff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Only positive parts of size at most both u and i contribute at rank i. -/
theorem filteredCoeff_append_diff (b l γ : ℝ) (T : Word) (u i : ℕ) :
    filteredCoeff b l γ (some (T ++ [u])) i - filteredCoeff b l γ (some T) i =
      ∑ d ∈ Finset.range (min u i),
        (filteredCoeff b l γ (some T) (i - (d + 1)) -
          filteredCoeff b l γ (lastPrefix d T) (i - (d + 1))) := by
  unfold filteredCoeff
  rw [← map_sub, filtered_append_diff, map_sum,
    ← Finset.sum_subset (Finset.range_mono (min_le_left u i))]
  · apply Finset.sum_congr rfl
    intro d hd
    have hdi : d + 1 ≤ i := by have := (Finset.mem_range.mp hd).trans_le (min_le_right u i); omega
    rw [coeff_X_pow_mul', ite_eq_left hdi, map_sub]
  · intro d hu hd
    simp only [Finset.mem_range] at hu hd
    rw [coeff_X_pow_mul', ite_eq_right (by omega)]

end

end Vatter
