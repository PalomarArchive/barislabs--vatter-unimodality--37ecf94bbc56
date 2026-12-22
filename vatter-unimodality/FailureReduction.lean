module

public import OrdinaryRectangle

/-! A fixed order at any interior maximum reduces to its unweighted witness. -/

@[expose] public section

namespace Vatter

open PowerSeries Set
noncomputable section

/-- The two failure modes, expressed in a common pole and rank. -/
inductive SplitFailure (M : ℕ) (b : ℝ) (X : Word) (k : ℕ) : Prop
  | geometric (hk : 2 ≤ k) (hneg : pathCoeff M b (some X) k ≤ 0)
      (hpos : 0 < pathCoeff M b (some X) (k + 1))
  | ordinary (hb : b = 0) (hF : OrdinaryFailure X k)

theorem SplitFailure.to_filter {M k : ℕ} {b : ℝ} {X : Word}
    (hF : SplitFailure M b X k) : FilterFailure M b X k := by
  cases hF with
  | geometric hk hneg hpos => exact geometric_filterFailure hk hneg hpos
  | ordinary hb hF => subst b; exact hF.to_filter

theorem SplitFailure.tilt_pos_of_one_le {M k : ℕ} {b l : ℝ} {X : Word}
    (hF : SplitFailure M b X k) (hl : 1 ≤ l) :
    0 < coeff (k + 1)
      (tiltFactor l * filteredSeries b (pathRate b) (pathCorrection M b) (some X)) := by
  cases hF with
  | geometric _ hneg hpos =>
    exact geometric_failure_tilt_pos (zero_le_one.trans hl) hneg hpos
  | ordinary hb hF =>
    subst b
    exact hF.tilt_pos (Or.inl (hF.ratio_bounds.2.trans hl))

theorem SplitFailure.transport {M k : ℕ} {b : ℝ} {X T : Word}
    (hF : SplitFailure M b X k) (hSeries : hostSeries X = hostSeries T) :
    SplitFailure M b T k := by
  cases hF with
  | geometric hk hneg hpos =>
    have h (i : ℕ) : pathCoeff M b (some X) i = pathCoeff M b (some T) i := by
      simp only [pathCoeff, filteredCoeff, filteredSeries, optionSeries_some, hSeries]
    exact .geometric hk ((h k).symm.trans_le hneg) (hpos.trans_eq (h _))
  | ordinary hb hF =>
    have h (i : ℕ) : profile (some X) i = profile (some T) i := by
      simpa only [coeff_hostSeries] using congrArg (coeff i) hSeries
    exact .ordinary hb ⟨hF.rank_ge_two, by simpa only [h] using hF.nonincrease,
      by simpa only [h] using hF.determinant⟩

/-- The cut bounds and positive high-rate test for one ordered split. -/
structure HighRectangle (M : ℕ) (b : ℝ) (H Y : Word) (k : ℕ) : Prop where
  left_room : M < k - pathCut M b H
  right_room : M < k - pathCut M b Y
  rate_eq : rectangleRate M b (pathCut M b H) Y (k - pathCut M b H) =
    witnessRate M Y (k - pathCut M b H)
  high : pathRate b < witnessRate M Y (k - pathCut M b H)
  tilted_pos : 0 < coeff (k + 1)
    (tiltFactor (witnessRate M Y (k - pathCut M b H)) *
      filteredSeries b (pathRate b) (pathCorrection M b) (some (H ++ M :: Y)))

/-- Both failure modes force an unweighted witness strictly above the path rate. -/
theorem SplitFailure.high_rectangle {M k : ℕ} {b : ℝ} {X H Y : Word}
    (hF : SplitFailure M b (H ++ M :: Y) k) (hM : 3 ≤ M) (hb : b ∈ Icc 0 1)
    (hL : LighterHypotheses X) (hH : Bounded M H) (hY : Bounded M Y)
    (hHp : PositiveHost H) (hYp : PositiveHost Y) (hHn : H ≠ []) (hYn : Y ≠ [])
    (hw : (H ++ M :: Y).sum ≤ X.sum) : HighRectangle M b H Y k := by
  have hH₁ := hHp.sum_pos hHn
  have hY₁ := hYp.sum_pos hYn
  obtain ⟨hv, hv'⟩ := filterFailure_cuts hM hL hH hY hHp hYp hHn hYn hw hb hF.to_filter
  let p := pathCut M b H
  let v := k - p
  have hk : p + v = k := by dsimp only [v]; omega
  have hwY : Y.sum < X.sum := by simp at hw; omega
  have hpost := path_smoothedPost (by omega : 2 ≤ M) (hL.geometric Y hYp hwY M hM hY) hb
  have hweighted := weightedWitnessRate_le_pathRate hM (one_le_pathCut M b H) hv hb hpost
    (fun hpM => show pathCut M b Y < v - (M - p) by omega)
  have hl : pathRate b < rectangleRate M b p Y v := by
    by_contra! hle
    cases hF with
    | geometric _ hneg hpos =>
      exact low_excludes_geometric_failure hM hv hb hL hHp hYp hH hY hH₁ hY₁ hw hk hle hneg hpos
    | ordinary hb₀ hF =>
      subst b
      have hr := low_ordinary_rate_lt_ratio hM hv hL hHp hYp hH hY hH₁ hY₁ hw hk
        (by simpa only [pathRate_zero] using hle) hF
      exact ordinary_failure_changed_cuts hM hv hL hHp hYp hH hY hH₁ hY₁ hw hk hF hr.1 hr.2
  have heq := rectangleRate_eq_witnessRate_of_high hl hweighted
  have ht := (show 1 ≤ pathRate b by
    simpa only [pathRate_zero] using (pathRate_mono (u := 0) le_rfl hb.1))
  rw [heq] at hl
  exact ⟨hv, hv', heq, hl, hF.tilt_pos_of_one_le (ht.trans hl.le)⟩

/-- The reduction applies in any equal-profile ordering, with the same lighter hypotheses. -/
theorem SplitFailure.high_rectangle_of_series_eq {M k : ℕ} {b : ℝ} {X T H Y : Word}
    (hF : SplitFailure M b T k) (hSeries : hostSeries T = hostSeries (H ++ M :: Y))
    (hM : 3 ≤ M) (hb : b ∈ Icc 0 1) (hL : LighterHypotheses X)
    (hH : Bounded M H) (hY : Bounded M Y) (hHp : PositiveHost H) (hYp : PositiveHost Y)
    (hHn : H ≠ []) (hYn : Y ≠ []) (hw : (H ++ M :: Y).sum ≤ X.sum) :
    HighRectangle M b H Y k :=
  (hF.transport hSeries).high_rectangle hM hb hL hH hY hHp hYp hHn hYn hw

end

end Vatter
