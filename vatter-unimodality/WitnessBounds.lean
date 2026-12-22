module

public import OrdinaryWitness

/-! Cumulative bounds for the witness and the single-test cap. -/

@[expose] public section


namespace Vatter

open Set

theorem witnessWindowSum_telescopes {j d : ℕ} (Y : Word) (hdj : d ≤ j) :
    witnessWindowSum Y j d = realCum Y j - realCum Y (j - d) := by
  induction d generalizing j with
  | zero => simp [witnessWindowSum]
  | succ d ih =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [witnessWindowSum_next, ih (by omega), realCum_succ]
      change _ = _ - realCum Y (n.succ - d.succ)
      rw [Nat.succ_sub_succ_eq_sub]
      ring

theorem witnessWindowSum_tilt (Y : Word) (j d : ℕ) (l : ℝ) :
    (∑ s ∈ Finset.range d,
      (profile (some Y) (j - s) - l * profile (some Y) (j - s - 1))) =
      witnessWindowSum Y j d - l * witnessWindowSum Y (j - 1) d := by
  simp only [witnessWindowSum, Finset.mul_sum, Finset.sum_sub_distrib, Nat.sub_sub, add_comm]

theorem witnessWindow_tilt_nonpos {M j d : ℕ} (hj : M < j) {Y : Word} (hd : d ≤ M) :
    (∑ s ∈ Finset.range d,
      (profile (some Y) (j - s) - witnessRate M Y j * profile (some Y) (j - s - 1))) ≤ 0 := by
  by_cases hd₀ : d = 0
  · simp [hd₀]
  rw [witnessWindowSum_tilt, sub_nonpos]
  have hl := witnessRate_nonneg M Y j
  exact ((witnessRate_le_iff_mul hj hl).mp le_rfl).2 d (by omega) hd

theorem witnessWindow_tilt_eq_zero {M j d : ℕ} {Y : Word}
    (h : witnessWindowRatio Y j d = witnessRate M Y j)
    (hden : 0 < witnessWindowSum Y (j - 1) d) :
    (∑ s ∈ Finset.range d,
      (profile (some Y) (j - s) - witnessRate M Y j * profile (some Y) (j - s - 1))) = 0 := by
  rw [witnessWindowSum_tilt, sub_eq_zero, ← h]
  exact (div_mul_cancel₀ _ hden.ne').symm

theorem profile_le_cumulativeRatio {i : ℕ} (hi : 2 ≤ i) (Y : Word) :
    profile (some Y) i ≤ realRatio Y (i - 1) * profile (some Y) (i - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  unfold profile realRatio
  exact_mod_cast rank_le_ratio_mul Y n

theorem witnessRate_le_cumulativeRatio {M j : ℕ} (hjM : M < j) (hj : 0 < j) (Y : Word) :
    witnessRate M Y j ≤ realRatio Y (j - 1) := by
  let l := realRatio Y (j - 1)
  have hl : 0 ≤ l := (by norm_num : (0 : ℝ) ≤ 1).trans (realRatio_ge_one Y _)
  apply (witnessRate_le_iff_mul hjM hl).mpr
  constructor
  · intro i hi
    exact (profile_le_cumulativeRatio (by omega) Y).trans
      (mul_le_mul_of_nonneg_right (realRatio_anti Y (by omega)) (profile_nonneg Y _))
  · intro d _ hdM
    rw [witnessWindowSum_telescopes Y (by omega), witnessWindowSum_telescopes Y (by omega)]
    have hmain : l * realCum Y (j - 1) = realCum Y j := by
      simpa only [show j - 1 + 1 = j by omega] using realRatio_mul Y (j - 1)
    have hprev : l * realCum Y (j - d - 1) ≤ realCum Y (j - d) := by
      have h := mul_le_mul_of_nonneg_right
        (realRatio_anti Y (show j - d - 1 ≤ j - 1 by omega)) (realCum_nonneg Y (j - d - 1))
      rw [realRatio_mul, show j - d - 1 + 1 = j - d by omega] at h
      exact h
    rw [show j - 1 - d = j - d - 1 by omega]
    linarith only [hmain, hprev]

theorem witnessRate_chain {M j v : ℕ} (hj : M < j) (hjv : j ≤ v) (Y : Word) :
    witnessRate M Y v ≤ witnessRate M Y j ∧ witnessRate M Y j ≤ realRatio Y (j - 1) ∧
      realRatio Y (j - 1) ≤ 2 :=
  ⟨witnessRate_antitone hj hjv Y, witnessRate_le_cumulativeRatio hj (by omega) Y,
    realRatio_le_two Y _⟩

/-- From the first rank after the cut, each ordinary ratio is bounded by the curve rate. -/
theorem ordinary_step_after_pathCut {M j : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {Y : Word} (hpost : SmoothedPost b (pathRate b) (pathCorrection M b) (some Y))
    (hj : 3 ≤ j) (hq : pathCut M b Y < j) :
    profile (some Y) j ≤ pathRate b * profile (some Y) (j - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  by_cases h : pathCoeff M b (some Y) n ≤ 0
  · exact hpost n (by omega) h
  · have hA := pathCoeff_nonpos_after_cut hM hb hq
    have ht := filteredCoeff_step b (pathRate b) (pathCorrection M b) (some Y)
      (by omega : 0 < n)
    change pathCoeff M b (some Y) (n + 1) = b * pathCoeff M b (some Y) n +
      (profile (some Y) (n + 1) - pathRate b * profile (some Y) n) at ht
    linarith only [hA, ht, mul_nonneg hb.1 (le_of_not_ge h)]

theorem later_ratio_after_pathCut {M j i : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {Y : Word} (hpost : SmoothedPost b (pathRate b) (pathCorrection M b) (some Y))
    (hj : 3 ≤ j) (hq : pathCut M b Y < j) (hi : j < i) : ordinaryRatio Y i ≤ pathRate b := by
  have ht : 1 ≤ pathRate b := by simpa only [pathRate_zero] using pathRate_mono le_rfl hb.1
  exact (ordinaryRatio_le_iff_mul (by omega) ((by norm_num : (0 : ℝ) ≤ 1).trans ht)).mpr
    (ordinary_step_after_pathCut hM hb hpost (by omega) (hq.trans hi))

theorem cumulativeRatio_le_single_cap {M j : ℕ} (hM : 3 ≤ M) (hj : M < j)
    {b : ℝ} (hb : b ∈ Icc 0 1) {Y : Word}
    (hpost : SmoothedPost b (pathRate b) (pathCorrection M b) (some Y)) (hq : pathCut M b Y < j) :
    realRatio Y (j - 1) ≤ 1 + pathRate b / 2 := by
  have ht : 1 ≤ pathRate b := by simpa only [pathRate_zero] using pathRate_mono le_rfl hb.1
  have hstep := ordinary_step_after_pathCut hM hb hpost (by omega : 3 ≤ j) hq
  have hc := realCum_succ Y (j - 2)
  have hc' := realCum_succ Y (j - 1)
  have h2 := mul_le_mul_of_nonneg_right (realRatio_le_two Y (j - 2)) (realCum_nonneg Y (j - 2))
  have hratio := realRatio_mul Y (j - 1)
  rw [realRatio_mul] at h2
  rw [show j - 2 + 1 = j - 1 by omega] at hc h2
  rw [show j - 1 + 1 = j by omega] at hc' hratio
  have hh : profile (some Y) (j - 1) ≤ realCum Y (j - 1) / 2 := by linarith only [hc, h2]
  have hp := mul_le_mul_of_nonneg_left hh ((by norm_num : (0 : ℝ) ≤ 1).trans ht)
  apply le_of_mul_le_mul_right _ (realCum_pos Y (j - 1))
  linarith only [hstep, hc', hratio, hp]

theorem witnessRate_le_single_cap {M j : ℕ} (hM : 3 ≤ M) (hj : M < j)
    {b : ℝ} (hb : b ∈ Icc 0 1) {Y : Word}
    (hpost : SmoothedPost b (pathRate b) (pathCorrection M b) (some Y)) (hq : pathCut M b Y < j) :
    witnessRate M Y j ≤ 1 + pathRate b / 2 :=
  (witnessRate_le_cumulativeRatio hj (by omega) Y).trans
    (cumulativeRatio_le_single_cap hM hj hb hpost hq)

end Vatter
