module

public import RectangleRate

/-! The nonpositive rectangle and the second outer sum. -/

@[expose] public section


namespace Vatter

open PowerSeries Set
noncomputable section

theorem tiltedRank_nonpos_after_witness {M v j : ℕ} (hj : v < j) {Y : Word} {l : ℝ}
    (hl : witnessRate M Y v ≤ l) : tiltedRank l Y j ≤ 0 := by
  have hl₀ := (witnessRate_nonneg M Y v).trans hl
  rw [tiltedRank_of_pos l Y (by omega), sub_nonpos]
  exact (ordinaryRatio_le_iff_mul (by omega : 0 < j) hl₀).mp
    ((ordinaryRatio_le_witnessRate Y hj).trans hl)

theorem path_rectangle_rest_nonpos {M v : ℕ} (hM : 3 ≤ M) (hv : M < v) {b l : ℝ}
    (hb : b ∈ Icc 0 1) {H Y : Word} (hH₁ : 0 < H.sum)
    (hG : SmoothedOrder b (pathRate b) (pathCorrection M b) (some H))
    (hl : rectangleRate M b (pathCut M b H) Y v ≤ l) :
    pathRectangleRest M b l H Y (pathCut M b H) v ≤ 0 := by
  let p := pathCut M b H
  have hp : 1 ≤ p := one_le_pathCut M b H
  have hl₀ := (rectangleRate_nonneg M b p Y v).trans hl
  have hw := (witnessRate_le_iff_mul hv hl₀).mp
    ((witnessRate_le_rectangleRate M b p Y v).trans hl)
  rw [path_rectangle_rest_rows (by omega) hb hv.le]
  apply add_nonpos
  · apply Finset.sum_nonpos
    intro i hi
    have hip : i + 1 ≤ p := by have := Finset.mem_range.mp hi; omega
    have hA : 0 ≤ pathCoeff M b (some H) (i + 1) := by
      cases i with
      | zero => exact pathCoeff_one_nonneg hM hb hH₁
      | succ i => exact (pathCoeff_pos_through_cut hG (by omega) hip).le
    apply mul_nonpos_of_nonneg_of_nonpos hA
    rw [tiltedRank_window_eq (by omega : M - (p - (i + 1)) ≤ v), sub_nonpos]
    by_cases hd : M - (p - (i + 1)) = 0
    · simp [hd, witnessWindowSum]
    · exact hw.2 _ (by omega) (by omega)
  · rw [weightedWindow_tilt_eq (by omega : M - p ≤ v), sub_nonpos]
    exact (weightedWitnessRate_le_iff_mul hp (by omega) hb hl₀).mp
      ((weightedWitnessRate_le_rectangleRate M b p Y v).trans hl)

theorem second_outer_term_nonpos {M v j : ℕ} (hj : v < j) {b l : ℝ} {H Y : Word}
    (hl : witnessRate M Y v ≤ l)
    (hL : ∀ i ≤ pathCut M b H, 0 ≤ pathGainCoeff M b H i) :
    tiltedRank l Y j * pathGainCoeff M b H (pathCut M b H + v + 1 - j) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (tiltedRank_nonpos_after_witness hj hl) (hL _ (by omega))

/-- Drop the rectangle and retain every second-tail term above `max v q`. -/
theorem path_rectangle_upper_keep {M v : ℕ} (hM : 3 ≤ M) (hv : M < v) {b l : ℝ}
    (hb : b ∈ Icc 0 1) {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y) (hH₁ : 0 < H.sum)
    (hG : SmoothedOrder b (pathRate b) (pathCorrection M b) (some H))
    (hL : ∀ i ≤ pathCut M b H, 0 ≤ pathGainCoeff M b H i)
    (hl : rectangleRate M b (pathCut M b H) Y v ≤ l) (q : ℕ) :
    let p := pathCut M b H
    let n := p + v + 1
    coeff n (tiltFactor l * filteredSeries b (pathRate b) (pathCorrection M b)
      (some (H ++ M :: Y))) ≤
        -(∑ j ∈ Finset.range (v + 1), pathCharge M b H (n - j) * appliedGainCoeff M b l Y j) +
        ∑ j ∈ Finset.Ioc (max v q) n, tiltedRank l Y j * pathGainCoeff M b H (n - j) := by
  dsimp only
  rw [path_rectangle_identity hH hY b l (by omega)]
  have hs (j : ℕ) (hj : v < j) := second_outer_term_nonpos (b := b) (H := H) hj
    ((witnessRate_le_rectangleRate M b _ Y v).trans hl) hL
  let n := pathCut M b H + v + 1
  let term := fun j => tiltedRank l Y j * pathGainCoeff M b H (n - j)
  have hsub : Finset.Ioc (max v q) n ⊆ Finset.Ioc v n :=
    Finset.Ioc_subset_Ioc (le_max_left _ _) le_rfl
  have hsums : (∑ j ∈ Finset.Ioc v n, term j) ≤ ∑ j ∈ Finset.Ioc (max v q) n, term j := by
    apply neg_le_neg_iff.mp
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun j hj _ => neg_nonneg.mpr (hs j (Finset.mem_Ioc.mp hj).1)
  have hr := path_rectangle_rest_nonpos hM hv hb hH₁ hG hl
  exact (add_le_of_nonpos_right hr).trans (add_le_add le_rfl hsums)

/-- With both nonpositive pieces discarded only the paid left tail remains. -/
theorem path_rectangle_upper {M v : ℕ} (hM : 3 ≤ M) (hv : M < v) {b l : ℝ}
    (hb : b ∈ Icc 0 1) {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y) (hH₁ : 0 < H.sum)
    (hG : SmoothedOrder b (pathRate b) (pathCorrection M b) (some H))
    (hL : ∀ i ≤ pathCut M b H, 0 ≤ pathGainCoeff M b H i)
    (hl : rectangleRate M b (pathCut M b H) Y v ≤ l) :
    let n := pathCut M b H + v + 1
    coeff n (tiltFactor l * filteredSeries b (pathRate b) (pathCorrection M b)
      (some (H ++ M :: Y))) ≤
      -(∑ j ∈ Finset.range (v + 1), pathCharge M b H (n - j) * appliedGainCoeff M b l Y j) := by
  have h := path_rectangle_upper_keep hM hv hb hH hY hH₁ hG hL hl (pathCut M b H + v + 1)
  dsimp only at h
  rw [max_eq_right (by omega : v ≤ pathCut M b H + v + 1)] at h
  simpa using h

end

end Vatter
