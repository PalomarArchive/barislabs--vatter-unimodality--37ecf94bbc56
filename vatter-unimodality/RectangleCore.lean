module

public import AppliedGain

/-! The two cut tails of a coefficient, with independent outer factors. -/

@[expose] public section


namespace Vatter

open PowerSeries
noncomputable section

def tiltedHost (l : ℝ) (Y : Word) : PowerSeries ℝ := tiltFactor l * hostSeries Y

def tiltedRank (l : ℝ) (Y : Word) (j : ℕ) : ℝ := coeff j (tiltedHost l Y)

@[simp] theorem tiltedRank_zero (l : ℝ) (Y : Word) : tiltedRank l Y 0 = 1 := by
  simp [tiltedRank, tiltedHost]

theorem tiltedRank_of_pos (l : ℝ) (Y : Word) {j : ℕ} (hj : 0 < j) :
    tiltedRank l Y j = profile (some Y) j - l * profile (some Y) (j - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp [tiltedRank, tiltedHost]

theorem coeff_through_mul_range (F G : PowerSeries ℝ) {v n : ℕ} (hv : v ≤ n) :
    coeff n (through F v * G) = ∑ j ∈ Finset.range (v + 1), coeff j F * coeff (n - j) G := by
  rw [coeff_mul_range]
  simp only [coeff_through, ite_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem coeff_beyond_mul_Ioc (F G : PowerSeries ℝ) (v n : ℕ) :
    coeff n (beyond F v * G) = ∑ j ∈ Finset.Ioc v n, coeff j F * coeff (n - j) G := by
  rw [coeff_mul_range]
  have hb (i) : coeff i (beyond F v) = if ¬i ≤ v then coeff i F else 0 := by
    rw [coeff_beyond, ite_not]
  simp only [hb, ite_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  omega

theorem coeff_mul_eq_through_of_zero {F G : PowerSeries ℝ} {v n : ℕ}
    (h : ∀ j ≤ n, v < j → coeff (n - j) G = 0) :
    coeff n (F * G) = coeff n (through F v * G) := by
  rw [coeff_mul_range, coeff_mul_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hn := Finset.mem_range.mp hj
  rw [coeff_through]
  by_cases hv : j ≤ v
  · rw [ite_eq_left hv]
  · rw [ite_eq_right hv, h j (by omega) (by omega), mul_zero, mul_zero]

/-- Generic exact rectangle split when the standalone left term has a linear multiplier. -/
theorem rectangle_coeff_split (K A B J : PowerSeries ℝ) (l : ℝ) (p v : ℕ) (hv : 0 < v) :
    let n := p + v + 1
    coeff n (tiltFactor l * A + J * B + K * A * B) =
      coeff n (beyond A p * (tiltFactor l + K * B)) +
        coeff n (beyond B v * (J + K * A)) +
        coeff n (through B v * (J + K * through A p)) := by
  dsimp only
  have he : tiltFactor l * A + J * B + K * A * B =
      beyond A p * (tiltFactor l + K * B) + beyond B v * (J + K * A) +
        through B v * (J + K * through A p) + tiltFactor l * through A p -
        beyond A p * (K * beyond B v) := by
    unfold beyond
    ring
  have hzero : coeff (p + v + 1) (tiltFactor l * through A p) = 0 := by
    rw [coeff_tilt_succ, coeff_through, coeff_through,
      ite_eq_right (by omega : ¬p + v + 1 ≤ p), ite_eq_right (by omega : ¬p + v ≤ p), mul_zero, sub_zero]
  rw [he]
  simp only [map_add, map_sub, hzero, coeff_two_tails_zero, add_zero, sub_zero]

def pathRectangleRest (M : ℕ) (b l : ℝ) (H Y : Word) (p v : ℕ) : ℝ :=
  coeff (p + v + 1) (through (tiltedHost l Y) v *
    (filterResidual M b (pathRate b) + kernel M *
      through (filteredSeries b (pathRate b) (pathCorrection M b) (some H)) p))

private theorem pathCharge_zero_through {M i : ℕ} {b : ℝ} {H : Word} (hi : i ≤ pathCut M b H) :
    pathCharge M b H i = 0 := by
  cases i with
  | zero => simp [pathCharge, pathChargeSeries, pathTail]
  | succ i =>
      rw [pathCharge_succ]
      simp only [pathTail, ite_eq_right (by omega : ¬pathCut M b H < i + 1),
        ite_eq_right (by omega : ¬pathCut M b H < i), mul_zero, sub_zero]

/-- The tilted coefficient with its left tail paid by the smoothed gain on the right. -/
theorem path_rectangle_identity {M : ℕ} {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y)
    (b l : ℝ) {v : ℕ} (hv : 0 < v) :
    let p := pathCut M b H
    let n := p + v + 1
    coeff n (tiltFactor l * filteredSeries b (pathRate b) (pathCorrection M b)
      (some (H ++ M :: Y))) =
        -(∑ j ∈ Finset.range (v + 1), pathCharge M b H (n - j) * appliedGainCoeff M b l Y j) +
        (∑ j ∈ Finset.Ioc v n, tiltedRank l Y j * pathGainCoeff M b H (n - j)) +
        pathRectangleRest M b l H Y p v := by
  let p := pathCut M b H
  let n := p + v + 1
  let A := filteredSeries b (pathRate b) (pathCorrection M b) (some H)
  let B := tiltedHost l Y
  let J := filterResidual M b (pathRate b)
  let D := tiltFactor l
  let K := kernel M
  change coeff n (D * filteredSeries b (pathRate b) (pathCorrection M b)
      (some (H ++ M :: Y))) = _
  have he : D * filteredSeries b (pathRate b) (pathCorrection M b) (some (H ++ M :: Y)) =
      D * A + J * B + K * A * B := by
    rw [filtered_maximum_split b (pathRate b) hH hY]
    dsimp [D, A, B, J, K]
    unfold gain tiltedHost
    ring
  have hfirst : coeff n (beyond A p * (D + K * B)) =
      -(∑ j ∈ Finset.range (v + 1), pathCharge M b H (n - j) * appliedGainCoeff M b l Y j) := by
    have htail : beyond A p = -pathTailSeries M b H := by
      ext i
      simp only [coeff_beyond, map_neg, coeff_pathTailSeries, pathTail, p]
      by_cases hi : i ≤ pathCut M b H
      · rw [ite_eq_left hi, ite_eq_right (not_lt_of_ge hi), neg_zero]
      · rw [ite_eq_right hi, ite_eq_left (lt_of_not_ge hi), neg_neg]
        rfl
    have htilt : D + K * B = D * gain M Y := by
      dsimp [D, K, B, tiltedHost, gain]
      ring
    have hpay : pathTailSeries M b H * (D * gain M Y) =
        (smoothFactor b l * gain M Y) * pathChargeSeries M b H := by
      rw [pathTailSeries_eq]
      unfold smoothFactor D
      ring
    rw [htail, htilt, neg_mul, hpay, map_neg]
    rw [coeff_mul_eq_through_of_zero (v := v) (fun j _ hj =>
      pathCharge_zero_through (by dsimp [n]; omega : n - j ≤ p)),
      coeff_through_mul_range _ _ (by dsimp [n]; omega : v ≤ n)]
    simp only [appliedGainCoeff, pathCharge, mul_comm]
  have hsecond : coeff n (beyond B v * (J + K * A)) =
      ∑ j ∈ Finset.Ioc v n, tiltedRank l Y j * pathGainCoeff M b H (n - j) := by
    rw [coeff_beyond_mul_Ioc]
    unfold K A J
    rw [← filter_gain]
    rfl
  rw [he, rectangle_coeff_split K A B J l p v hv]
  change coeff n (beyond A p * (D + K * B)) + coeff n (beyond B v * (J + K * A)) +
      pathRectangleRest M b l H Y p v = _
  rw [hfirst, hsecond]

end

end Vatter
