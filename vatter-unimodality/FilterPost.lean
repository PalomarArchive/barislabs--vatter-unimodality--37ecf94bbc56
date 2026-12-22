module

public import FilterPath

/-! Passing from one smoothed sign step to the ordinary bound at the same rank. -/

@[expose] public section


namespace Vatter

open Set

private theorem option_profile_nonneg (W : Option Word) (i : ℕ) : 0 ≤ profile W i := by
  cases W with
  | none => simp
  | some X => exact profile_nonneg X i

/-- A continuous family with the sign step at degree `i` gives the ordinary bound there. -/
theorem filtered_post_at {l γ : ℝ → ℝ} {W : Option Word} {b : ℝ} {i : ℕ}
    (hb : 0 ≤ b) (hi : 2 ≤ i)
    (hcont : ContinuousOn (fun z => filteredCoeff z (l z) (γ z) W i) (Icc 0 b))
    (hmono : ∀ z ∈ Icc 0 b, l z ≤ l b)
    (hstep : ∀ z ∈ Icc 0 b, filteredCoeff z (l z) (γ z) W i ≤ 0 →
      filteredCoeff z (l z) (γ z) W (i + 1) ≤ 0)
    (hneg : filteredCoeff b (l b) (γ b) W i ≤ 0) :
    profile W (i + 1) ≤ l b * profile W i := by
  let A := fun z => filteredCoeff z (l z) (γ z) W i
  have hex : ∃ z ∈ Icc 0 b, A z ≤ 0 ∧ z * A z = 0 := by
    by_cases h0 : A 0 ≤ 0
    · exact ⟨0, ⟨le_rfl, hb⟩, h0, zero_mul _⟩
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hb hcont
        (show 0 ∈ Icc (A b) (A 0) from ⟨hneg, le_of_not_ge h0⟩)
      change A z = 0 at hz0
      exact ⟨z, hz, hz0.le, by rw [hz0, mul_zero]⟩
  obtain ⟨z, hz, hzi, hzprod⟩ := hex
  have hn := hstep z hz hzi
  rw [filteredCoeff_step _ _ _ _ (by omega), show z * filteredCoeff z (l z) (γ z) W i = 0
    from hzprod, zero_add, sub_nonpos] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (hmono z hz) (option_profile_nonneg W i))

theorem path_post_at {M i : ℕ} (hM : 2 ≤ M) (hi : 2 ≤ i) {b : ℝ} (hb : b ∈ Icc 0 1)
    {W : Option Word}
    (hstep : ∀ z ∈ Icc (0 : ℝ) b, pathCoeff M z W i ≤ 0 → pathCoeff M z W (i + 1) ≤ 0)
    (hneg : pathCoeff M b W i ≤ 0) : profile W (i + 1) ≤ pathRate b * profile W i := by
  apply filtered_post_at hb.1 hi _ (fun z hz => pathRate_mono hz.1 hz.2) hstep hneg
  exact (continuousOn_pathCoeff hM W i).mono (Icc_subset_Icc_right hb.2)

/-- The full family of sign rules yields the ordinary bound at each pole. -/
theorem path_smoothedPost {M : ℕ} (hM : 2 ≤ M) {W : Option Word}
    (hG : ∀ b ∈ Icc (0 : ℝ) 1, SmoothedOrder b (pathRate b) (pathCorrection M b) W)
    {b : ℝ} (hb : b ∈ Icc 0 1) : SmoothedPost b (pathRate b) (pathCorrection M b) W := by
  intro i hi hneg
  exact path_post_at hM hi hb
    (fun z hz => hG z (Icc_subset_Icc_right hb.2 hz) i hi) hneg

/-- At a positive degree, raising the correction weakens the test if `b ≤ l`. -/
theorem filteredCoeff_corr_antitone {b l γ γ' : ℝ} (hb : 0 ≤ b) (hbl : b ≤ l) (hγ : γ' ≤ γ)
    (W : Option Word) {i : ℕ} (hi : 0 < i) :
    filteredCoeff b l γ W i ≤ filteredCoeff b l γ' W i := by
  cases i with
  | zero => omega
  | succ n =>
      simp only [filteredCoeff_succ_sum, sub_le_sub_iff_left]
      gcongr

theorem smoothedPost_of_le_correction {b l γ γ' : ℝ} (hb : 0 ≤ b) (hbl : b ≤ l) (hγ : γ' ≤ γ)
    {W : Option Word} (hpost : SmoothedPost b l γ W) : SmoothedPost b l γ' W := by
  intro i hi hneg
  exact hpost i hi ((filteredCoeff_corr_antitone hb hbl hγ W (by omega)).trans hneg)

theorem smoothedOrder_of_post {b l γ : ℝ} (hb : 0 ≤ b) {W : Option Word}
    (hpost : SmoothedPost b l γ W) : SmoothedOrder b l γ W := by
  intro i hi hneg
  rw [filteredCoeff_step _ _ _ _ (by omega)]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb hneg) (sub_nonpos.mpr (hpost i hi hneg))

theorem path_smoothedPost_of_le_correction {M : ℕ} (hM : 2 ≤ M) {W : Option Word}
    (hG : ∀ z ∈ Icc (0 : ℝ) 1, SmoothedOrder z (pathRate z) (pathCorrection M z) W)
    {b γ : ℝ} (hb : b ∈ Icc 0 1) (hγ : γ ≤ pathCorrection M b) :
    SmoothedPost b (pathRate b) γ W := by
  have hl : b ≤ pathRate b := sub_nonneg.mp
    (le_trans (by norm_num : (0 : ℝ) ≤ 13 / 20) (pathDelta_bounds hb).1)
  exact smoothedPost_of_le_correction hb.1 hl hγ (path_smoothedPost hM hG hb)

/-- The family at a smaller ceiling suffices for the sign rule at a larger one. -/
theorem path_lift_ceiling {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {W : Option Word}
    (hG : ∀ z ∈ Icc (0 : ℝ) 1, SmoothedOrder z (pathRate z) (pathCorrection M z) W)
    {b : ℝ} (hb : b ∈ Icc 0 1) : SmoothedOrder b (pathRate b) (pathCorrection N b) W :=
  smoothedOrder_of_post hb.1 (path_smoothedPost_of_le_correction hM hG hb
    (pathCorrection_antitone hM hMN hb))

end Vatter
