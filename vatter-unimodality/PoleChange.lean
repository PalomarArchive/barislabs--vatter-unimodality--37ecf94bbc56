module

public import FilterPrefix

/-! Changing the pole while holding the rate fixed. -/

@[expose] public section


namespace Vatter

open Set VatterSigns PowerSeries

private theorem bracket_growth {z b : ℝ} (hz : 0 ≤ z) (hzb : z ≤ b) (hb : b ≤ 1) {M : ℕ}
    (hM : 3 ≤ M) : (1 + b - z) * bracket z M ≤ bracket b M := by
  have hz1 : z ≤ 1 := hzb.trans hb
  have hpow (n : ℕ) : (1 + b - z) * z ^ (n + 1) ≤ b ^ (n + 1) := by
    have h : (1 + b - z) * z ≤ b := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hzb) (sub_nonneg.mpr hz1)]
    rw [pow_succ, pow_succ, ← mul_assoc, mul_comm (1 + b - z), mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hz _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hzb _) (hz.trans hzb))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction n with
  | zero =>
      have hzs : z ^ 2 ≤ z := by nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz1)]
      norm_num [bracket, prefixSum]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hzb) (sub_nonneg.mpr (hzs.trans hzb))]
  | succ n ih =>
      rw [Nat.add_succ, bracket_succ, bracket_succ, mul_add]
      have hterm := hpow (2 + n)
      rw [show 2 + n + 1 = 3 + n by omega] at hterm
      exact add_le_add (ih (by omega)) hterm

private theorem bracket_telescopes (b : ℝ) (M : ℕ) :
    (1 - b) * bracket b M = 1 - b ^ M := by
  induction M with
  | zero => simp [bracket, prefixSum]
  | succ n ih =>
      rw [bracket_succ, pow_succ]
      linarith only [ih]

private theorem one_add_correction {M : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1) :
    1 + pathCorrection M b = bracket b M / (bracket b M - b ^ M) := by
  have hd := (path_den_pos hM hb).ne'
  unfold pathCorrection
  field_simp; ring

/-- The degree-zero input pays for changing the correction, without derivatives. -/
theorem correction_change_le {M : ℕ} (hM : 3 ≤ M) {z b : ℝ} (hz : 0 ≤ z) (hzb : z ≤ b)
    (hb : b ≤ 1) : pathCorrection M b - pathCorrection M z ≤
      (b - z) * (1 + pathCorrection M z) := by
  have ub : b ∈ Icc 0 1 := ⟨hz.trans hzb, hb⟩
  have uz : z ∈ Icc 0 1 := ⟨hz, hzb.trans hb⟩
  have hM2 : 2 ≤ M := by omega
  suffices hh : 1 + pathCorrection M b ≤ (1 + b - z) * (1 + pathCorrection M z) by
    linarith only [hh]
  rw [one_add_correction hM2 ub, one_add_correction hM2 uz, ← mul_div_assoc,
    div_le_div_iff₀ (path_den_pos hM2 ub) (path_den_pos hM2 uz)]
  have hden (u : ℝ) : bracket u M - u ^ M = (2 - u) * bracket u M - 1 := by
    linarith only [bracket_telescopes u M]
  rw [hden z, hden b]
  have hzS : 0 ≤ bracket z M := by linarith [one_le_bracket hz (by omega : 0 < M)]
  have hbS : 0 ≤ bracket b M := by
    linarith [one_le_bracket (hz.trans hzb) (by omega : 0 < M)]
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hzb) (sub_nonneg.mpr hb))
    (mul_nonneg hbS hzS)
  nlinarith only [h, bracket_growth hz hzb hb hM]

theorem correction_compensated {M : ℕ} (hM : 3 ≤ M) {z b l : ℝ} (hz : 0 ≤ z) (hzb : z ≤ b)
    (hb : b ≤ 1) (hbl : b ≤ l) (hδ : l - b ≤ 1) :
    (l - b) * (pathCorrection M b - pathCorrection M z) ≤
      (b - z) * (1 + pathCorrection M z) := by
  have hzγ := pathCorrection_nonneg (by omega : 2 ≤ M) ⟨hz, hzb.trans hb⟩
  exact (mul_le_mul_of_nonneg_left (correction_change_le hM hz hzb hb) (sub_nonneg.mpr hbl)).trans
    (mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hzb) (by linarith)) hδ)

theorem smoothFactor_trans (b z l : ℝ) :
    smoothFactor b z * smoothFactor z l = smoothFactor b l := by
  rw [show smoothFactor b z = geomSeries b * tiltFactor z from mul_comm _ _, mul_assoc,
    tilt_smoothFactor, mul_comm, smoothFactor]

theorem filtered_changePole (b z l γ γ' : ℝ) (W : Option Word) :
    filteredSeries b l γ W = smoothFactor b z * filteredSeries z l γ' W +
      smoothFactor b l * C (γ - γ') := by
  simp only [filteredSeries, ← mul_assoc, smoothFactor_trans, map_sub]
  ring

private theorem coeff_smooth_mul_succ (b z : ℝ) (F : PowerSeries ℝ) (n : ℕ) :
    coeff (n + 1) (smoothFactor b z * F) = coeff (n + 1) F +
      (b - z) * ∑ j ∈ Finset.range (n + 1), b ^ (n - j) * coeff j F := by
  rw [mul_comm, coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, coeff_smooth_zero, mul_one,
    add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show n + 1 - j = (n - j) + 1 by have := Finset.mem_range.mp hj; omega, coeff_smooth_succ]
  ring

theorem filteredCoeff_changePole_succ (b z l γ γ' : ℝ) (W : Option Word) (n : ℕ) :
    filteredCoeff b l γ W (n + 1) = filteredCoeff z l γ' W (n + 1) +
      ((b - z) * ∑ j ∈ Finset.range (n + 1), b ^ (n - j) * filteredCoeff z l γ' W j) +
        (b - l) * b ^ n * (γ - γ') := by
  unfold filteredCoeff
  rw [filtered_changePole b z l γ γ' W, map_add, coeff_smooth_mul_succ,
    coeff_mul_C, coeff_smooth_succ]

/-- Transport strict positivity when the zeroth coefficient covers the correction. -/
theorem positive_of_changePole {b z l γ γ' : ℝ} {W : Option Word} {n : ℕ}
    (hb : 0 ≤ b) (hzb : z ≤ b)
    (hpay : (l - b) * (γ - γ') ≤ (b - z) * filteredCoeff z l γ' W 0)
    (hprev : ∀ j ≤ n, 0 ≤ filteredCoeff z l γ' W j)
    (hpos : 0 < filteredCoeff z l γ' W (n + 1)) : 0 < filteredCoeff b l γ W (n + 1) := by
  have hsum : b ^ n * filteredCoeff z l γ' W 0 ≤
      ∑ j ∈ Finset.range (n + 1), b ^ (n - j) * filteredCoeff z l γ' W j := by
    simpa only [Nat.sub_zero] using Finset.single_le_sum
      (fun j hj => mul_nonneg (pow_nonneg hb (n - j))
        (hprev j (by have := Finset.mem_range.mp hj; omega)))
      (Finset.mem_range.mpr (Nat.succ_pos n) : 0 ∈ Finset.range (n + 1))
  rw [filteredCoeff_changePole_succ b z l γ γ' W]
  have h1 := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hzb)
  have h2 := mul_le_mul_of_nonneg_left hpay (pow_nonneg hb n)
  linarith only [h1, h2, hpos]

end Vatter
