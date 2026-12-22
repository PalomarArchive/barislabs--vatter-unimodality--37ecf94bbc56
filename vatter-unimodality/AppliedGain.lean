module

public import WitnessBounds

/-! The actual smoothed gain, its rate dependence and its first `M` signs. -/

@[expose] public section


namespace Vatter

open PowerSeries

noncomputable section

/-- The `j`th coefficient of the gain filtered at pole `b` and rate `l`. -/
def appliedGainCoeff (M : ℕ) (b l : ℝ) (Y : Word) (j : ℕ) : ℝ :=
  coeff j (smoothFactor b l * gain M Y)

@[simp] theorem appliedGainCoeff_at_pathRate (M : ℕ) (b : ℝ) (Y : Word) (j : ℕ) :
    appliedGainCoeff M b (pathRate b) Y j = pathGainCoeff M b Y j := rfl

theorem profile_prefix_mono {T U : Word} (hTU : T <+: U) (i : ℕ) :
    profile (some T) i ≤ profile (some U) i := by
  obtain ⟨S, rfl⟩ := hTU
  rw [profile_eq_card, profile_eq_card]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro W hW
  obtain ⟨hf, hw⟩ := mem_wordsOfWeight.mp hW
  exact mem_wordsOfWeight.mpr ⟨by simpa using fits_append hf (Fits.nil S), hw⟩

theorem gain_coeff_nonneg {M : ℕ} {Y : Word} (hY : Bounded M Y) (i : ℕ) :
    0 ≤ coeff i (gain M Y) := by
  rw [gain_eq_append M Y hY, map_sub, coeff_hostSeries, coeff_hostSeries, sub_nonneg]
  exact profile_prefix_mono (List.prefix_append _ _) i

@[simp] theorem gain_coeff_zero (M : ℕ) (Y : Word) : coeff 0 (gain M Y) = 0 := by
  rw [gain, map_add, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero, coeff_zero_one,
    coeff_kernel_zero, coeff_hostSeries, profile_zero]
  norm_num

theorem geom_gain_coeff_nonneg {M : ℕ} {b : ℝ} (hb : 0 ≤ b) {Y : Word}
    (hY : Bounded M Y) (i : ℕ) : 0 ≤ coeff i (geomSeries b * gain M Y) := by
  rw [coeff_mul_range]
  exact Finset.sum_nonneg fun j _ => mul_nonneg
    (by simpa only [coeff_geomSeries] using pow_nonneg hb j) (gain_coeff_nonneg hY _)

@[simp] theorem appliedGainCoeff_zero (M : ℕ) (b l : ℝ) (Y : Word) :
    appliedGainCoeff M b l Y 0 = 0 := by
  simp [appliedGainCoeff, smoothFactor, mul_assoc, coeff_mul_range]

theorem appliedGainCoeff_succ (M : ℕ) (b l : ℝ) (Y : Word) (i : ℕ) :
    appliedGainCoeff M b l Y (i + 1) = coeff (i + 1) (geomSeries b * gain M Y) -
      l * coeff i (geomSeries b * gain M Y) := by
  rw [appliedGainCoeff, smoothFactor, mul_assoc, coeff_tilt_succ]

theorem appliedGainCoeff_rate_diff (M : ℕ) (b l r : ℝ) (Y : Word) (i : ℕ) :
    appliedGainCoeff M b l Y (i + 1) - appliedGainCoeff M b r Y (i + 1) =
      (r - l) * coeff i (geomSeries b * gain M Y) := by
  rw [appliedGainCoeff_succ, appliedGainCoeff_succ]
  ring

theorem appliedGainCoeff_antitone {M : ℕ} {b : ℝ} (hb : 0 ≤ b) {Y : Word}
    (hY : Bounded M Y) (i : ℕ) : Antitone fun l => appliedGainCoeff M b l Y i := by
  intro l r hlr
  cases i with
  | zero => simp
  | succ i =>
      apply sub_nonneg.mp
      rw [appliedGainCoeff_rate_diff]
      exact mul_nonneg (sub_nonneg.mpr hlr) (geom_gain_coeff_nonneg hb hY i)

theorem realCum_eq_sum (Y : Word) (n : ℕ) :
    realCum Y n = ∑ j ∈ Finset.range (n + 1), profile (some Y) j := by
  induction n with
  | zero => simp
  | succ n ih => rw [realCum_succ, Finset.sum_range_succ, ih]

/-- The early gain coefficient is `(2 - ℓ_i) C_{i-1}`. -/
theorem early_gain_formula {M i : ℕ} (hi : 0 < i) (hiM : i ≤ M) (Y : Word) :
    coeff i (gain M Y) = (2 - realRatio Y (i - 1)) * realCum Y (i - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [gain, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero _), zero_add, mul_comm,
    coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, coeff_kernel_zero, coeff_hostSeries,
    Nat.succ_sub_one]
  have hs : (∑ j ∈ Finset.range (n + 1), coeff j (hostSeries Y) * coeff (n + 1 - j) (kernel M)) =
      realCum Y n := by
    rw [realCum_eq_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [coeff_hostSeries, show n + 1 - j = (n - j) + 1 by omega, coeff_kernel_succ,
      ite_eq_left (by omega), mul_one]
  rw [hs, sub_mul, realRatio_mul, realCum_succ]
  ring

theorem early_gain_step {M n : ℕ} (hn : n + 2 ≤ M) (Y : Word) :
    realRatio Y n * coeff (n + 1) (gain M Y) ≤ coeff (n + 2) (gain M Y) := by
  rw [early_gain_formula (by omega : 0 < n + 1) (by omega) Y,
    early_gain_formula (by omega : 0 < n + 2) hn Y]
  simp only [Nat.add_sub_cancel]
  have hratio := realRatio_anti Y (Nat.le_succ n)
  calc
    _ = (2 - realRatio Y n) * realCum Y (n + 1) := by rw [← realRatio_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hratio _) (realCum_nonneg Y _)

theorem early_gain_at_witness {M v i : ℕ} (hv : M < v) (hi : i ≤ M) {Y : Word}
    (hY : Bounded M Y) : 0 ≤ coeff i (tiltFactor (witnessRate M Y v) * gain M Y) := by
  cases i with
  | zero => simp
  | succ n =>
      rw [coeff_tilt_succ, sub_nonneg]
      cases n with
      | zero => simpa using gain_coeff_nonneg hY 1
      | succ n =>
          have h := (witnessRate_le_cumulativeRatio hv (by omega) Y).trans
            (realRatio_anti Y (show n ≤ v - 1 by omega))
          exact (mul_le_mul_of_nonneg_right h (gain_coeff_nonneg hY _)).trans
            (early_gain_step (by omega) Y)

/-- The unweighted witness satisfies the smoothed gain sign at every early degree. -/
theorem early_appliedGain_nonneg {M v i : ℕ} (hv : M < v) (hi : i ≤ M) {Y : Word}
    (hY : Bounded M Y) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ appliedGainCoeff M b (witnessRate M Y v) Y i := by
  rw [appliedGainCoeff, smoothFactor, mul_assoc, mul_left_comm, coeff_mul_range]
  apply Finset.sum_nonneg
  intro j _
  rw [coeff_geomSeries]
  exact mul_nonneg (pow_nonneg hb _) (early_gain_at_witness hv (by omega) hY)

end

end Vatter
