module

public import OrdinarySegments

/-! The replacement cuts for the remaining small-rate ordinary failure. -/

@[expose] public section


namespace Vatter

open Set PowerSeries
noncomputable section

/-- The right cut with a nonpositive full window and nonnegative gain through the cut. -/
theorem choose_ordinary_right_cut {M v : ℕ} (hM : 0 < M) (hv : M < v) {X Y : Word}
    (hL : LighterHypotheses X) (hYp : PositiveHost Y) (hY : Bounded M Y) (hY₁ : 0 < Y.sum)
    (hw : (Y ++ [M]).sum ≤ X.sum) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hwit : witnessRate M Y v ≤ r) :
    ∃ c, 0 < c ∧ c ≤ v ∧
      (∀ j > c, tiltedRank r Y j ≤ 0) ∧
      (∀ j ≤ c, 0 ≤ coeff j (tiltFactor r * gain M Y)) ∧
      (∀ d ≤ M, rawTerminalWindow Y r c d ≤ 0) := by
  have hYL : Y.sum < X.sum := by simp at hw; omega
  have hO := hL.ordinary Y hYp hYL
  let h := ordinaryTiltCut r Y
  have hh₁ : 1 ≤ h := one_le_ordinaryTiltCut r Y
  have hpos (i : ℕ) (hi : i ≤ h) := tiltedRank_pos_through_ordinaryCut hY₁ hO hr hi
  have hneg (i : ℕ) (hi : h < i) := tiltedRank_nonpos_after_ordinaryCut hr₀ hi
  have hBv : tiltedRank r Y v ≤ 0 := by
    rw [tiltedRank_of_pos r Y (by omega), sub_nonpos]
    have h := ((witnessRate_le_iff_mul hv hr₀).mp hwit).2 1 le_rfl hM
    simpa [witnessWindowSum] using h
  have hhv : h < v := lt_of_not_ge fun hn => (hpos v hn).not_ge hBv
  have hvwindow : rawTerminalWindow Y r v M ≤ 0 := by
    rw [rawTerminalWindow, min_eq_left (by omega : M ≤ v + 1), tiltedRank_window_eq hv.le,
      sub_nonpos]
    exact ((witnessRate_le_iff_mul hv hr₀).mp hwit).2 M hM le_rfl
  have hex : ∃ c, h < c ∧ rawTerminalWindow Y r c M ≤ 0 := ⟨v, hhv, hvwindow⟩
  let c := Nat.find hex
  have hc := Nat.find_spec hex
  have hcv : c ≤ v := Nat.find_min' hex ⟨hhv, hvwindow⟩
  refine ⟨c, by omega, hcv, fun j hj => hneg j (hc.1.trans hj), ?_, ?_⟩
  · intro j hj
    by_cases hjh : j ≤ h
    · exact ordinary_gain_nonneg_of_pos hM hr₀ hr.le hL hYp hY hw (hpos j hjh)
    · have hprev : 0 ≤ rawTerminalWindow Y r (j - 1) M := by
        by_cases hprevh : j - 1 ≤ h
        · exact Finset.sum_nonneg fun s _ => (hpos _ (by omega)).le
        · by_contra! hh
          have hm : c ≤ j - 1 := Nat.find_min' hex ⟨lt_of_not_ge hprevh, hh.le⟩
          omega
      rw [ordinary_gain_coeff_of_preceding_window (by omega), sub_nonneg]
      exact (hneg j (lt_of_not_ge hjh)).trans hprev
  · intro d hd
    exact rawTerminalWindow_shorten_nonpos hd (fun i hi => (hpos i hi).le) hneg hc.2

def changedLeftRate (H : Word) (u : ℕ) : ℝ := ordinaryRatio H (u + 1)

theorem changedLeftRate_bounds {M u : ℕ} (hM : 3 ≤ M) {H : Word}
    (hu : pathCut M 0 H ≤ u) : changedLeftRate H u ∈ Icc (0 : ℝ) 1 := by
  have hp := one_le_pathCut M 0 H
  have hA := pathCoeff_nonpos_after_cut hM ⟨le_rfl, zero_le_one⟩
    (lt_of_le_of_lt hu (Nat.lt_succ_self u))
  rw [pathCoeff_zero_pole (by omega), Nat.succ_sub_one, sub_nonpos] at hA
  refine ⟨div_nonneg (profile_nonneg H _) (profile_nonneg H _), ?_⟩
  apply (ordinaryRatio_le_iff_mul (by omega : 0 < u + 1) zero_le_one).mpr
  rwa [Nat.succ_sub_one, one_mul]

theorem changedLeftRate_step_zero (H : Word) (u : ℕ) :
    tiltedRank (changedLeftRate H u) H (u + 1) = 0 := by
  rw [tiltedRank_of_pos _ H (Nat.succ_pos _), Nat.succ_sub_one, changedLeftRate,
    ordinaryRatio, Nat.succ_sub_one]
  by_cases hz : profile (some H) u = 0
  · have hw := (profile_eq_zero_iff H _).mp hz
    rw [(profile_eq_zero_iff H _).mpr (by omega : H.sum < u + 1), hz, mul_zero, sub_zero]
  · rw [div_mul_cancel₀ _ hz, sub_self]

private theorem left_pos_at_lower_rate {H : Word} (hH₁ : 0 < H.sum) (hO : OrdinaryCondition H)
    {u i : ℕ} (hi : i ≤ u + 1) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < changedLeftRate H u)
    (hμ : changedLeftRate H u ≤ 1) : 0 < tiltedRank r H i := by
  by_cases hz : i = 0
  · simp [hz]
  by_cases ho : i = 1
  · simpa only [ho] using tiltedRank_one_pos hH₁ (hr.trans_le hμ)
  have hnext : 0 < tiltedRank r H (u + 1) := by
    rw [tiltedRank_of_pos r H (Nat.succ_pos _), sub_pos]
    exact lt_of_not_ge fun h => hr.not_ge ((ordinaryRatio_le_iff_mul (Nat.succ_pos u) hr₀).mpr h)
  exact ordinary_tilt_pos_before hO (hr.le.trans hμ) (by omega) hi hnext

/-- The left rate at the changed cut supplies both the raw signs and the tilted gain. -/
theorem changed_ordinary_left_cut {M u : ℕ} (hM : 3 ≤ M) {X H : Word} (hL : LighterHypotheses X)
    (hHp : PositiveHost H) (hH : Bounded M H) (hH₁ : 0 < H.sum)
    (hw : (H ++ [M]).sum ≤ X.sum) (hu : pathCut M 0 H ≤ u) :
    let μ := changedLeftRate H u
    (∀ i ≤ u, 0 ≤ tiltedRank μ H i) ∧
      (∀ i > u, tiltedRank μ H i ≤ 0) ∧
      (∀ i ≤ u, 0 ≤ coeff i (tiltFactor μ * gain M H)) := by
  let μ := changedLeftRate H u
  have hμ := changedLeftRate_bounds hM hu
  have hu₁ := (one_le_pathCut M 0 H).trans hu
  have hHL : H.sum < X.sum := by simp at hw; omega
  have hO := hL.ordinary H hHp hHL
  have hend := changedLeftRate_step_zero H u
  change (∀ i ≤ u, 0 ≤ tiltedRank μ H i) ∧ (∀ i > u, tiltedRank μ H i ≤ 0) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases hi₀ : i = 0
    · simp [hi₀]
    rw [tiltedRank_of_pos μ H (by omega), sub_nonneg]
    by_contra! hn
    have hden : 0 < profile (some H) (i - 1) := by
      by_contra! hd
      rw [le_antisymm hd (profile_nonneg H _), mul_zero] at hn
      exact hn.not_ge (profile_nonneg H _)
    let q := ordinaryRatio H i
    have hq : q < μ := (div_lt_iff₀ hden).mpr hn
    have hq₀ : 0 ≤ q := div_nonneg (profile_nonneg H _) hden.le
    have hpos := left_pos_at_lower_rate hH₁ hO (hi.trans (Nat.le_succ u)) hq₀ hq hμ.2
    rw [tiltedRank_of_pos q H (by omega), sub_pos] at hpos
    exact hpos.not_ge ((ordinaryRatio_le_iff_mul (by omega : 0 < i) hq₀).mp le_rfl)
  · intro i hi
    exact ordinary_tilt_nonpos_after hO hμ.2 (by omega : 2 ≤ u + 1) (by omega) hend.le
  · intro i hi
    change 0 ≤ coeff i (tiltFactor μ * gain M H)
    by_cases hz : μ = 0
    · rw [hz, show tiltFactor (0 : ℝ) = 1 by simp [tiltFactor], one_mul]
      exact gain_coeff_nonneg hH i
    · rw [← appliedGainCoeff_zero_pole]
      apply appliedGainCoeff_nonneg_of_lt_rates le_rfl (lt_of_le_of_ne hμ.1 (Ne.symm hz)) hH
      intro r hr
      rw [appliedGainCoeff_zero_pole]
      exact ordinary_gain_nonneg_of_pos (by omega) hr.1.le (hr.2.le.trans hμ.2) hL hHp hH hw
        (left_pos_at_lower_rate hH₁ hO (hi.trans (Nat.le_succ u)) hr.1.le hr.2 hμ.2)

end

end Vatter
