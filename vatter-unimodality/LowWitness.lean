module

public import LowWindow

/-! The three ordinary witness cases and the weighted case at the original pole. -/

@[expose] public section


namespace Vatter

open Set

theorem filtered_prev_pos_of_tiltedRank {b l γ : ℝ} {Y : Word}
    (hpost : SmoothedPost b l γ (some Y)) {i : ℕ} (hi : 2 ≤ i)
    (hraw : 0 < tiltedRank l Y (i + 1)) : 0 < filteredCoeff b l γ (some Y) i := by
  by_contra! hh
  rw [tiltedRank_of_pos l Y (by omega), Nat.add_sub_cancel, sub_pos] at hraw
  exact hraw.not_ge (hpost i hi hh)

theorem tiltedRank_end_window {M v : ℕ} (hM : 0 < M) (hv : M < v) {Y : Word}
    (hY : Bounded M Y) (l : ℝ) :
    tiltedRank l (Y ++ [M]) (v + 1) = ∑ s ∈ Finset.range M, tiltedRank l Y (v - s) := by
  rw [tiltedRank_of_pos l (Y ++ [M]) (by omega),
    ordinary_end_diff_window hM hY (by omega), backwardWindow]
  apply Finset.sum_congr rfl
  intro s hs
  have h := Finset.mem_range.mp hs
  rw [tiltedRank_of_pos l Y (by omega), show v + 1 - (s + 1) = v - s by omega]

theorem maximizingWindow_first_step {M v d : ℕ} (hv : M < v) (hd : 1 ≤ d) (hdM : d ≤ M)
    {Y : Word} (he : witnessWindowRatio Y v d = witnessRate M Y v)
    (hden : 0 < witnessWindowSum Y (v - 1) d) :
    0 < profile (some Y) (v - d) ∧
      witnessRate M Y v * profile (some Y) (v - d) ≤ profile (some Y) (v - d + 1) := by
  constructor
  · by_contra! hn
    have hzero := le_antisymm hn (profile_nonneg Y _)
    have hw := (profile_eq_zero_iff Y _).mp hzero
    have hs : witnessWindowSum Y (v - 1) d = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hsd := Finset.mem_range.mp hs
      exact (profile_eq_zero_iff Y _).mpr (by omega)
    exact hden.not_ge hs.le
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    have h₀ := witnessWindow_tilt_eq_zero he hden
    have h₁ := witnessWindow_tilt_nonpos (Y := Y) hv (show e ≤ M by omega)
    rw [Finset.sum_range_succ, show v - e = v - (e + 1) + 1 by omega, Nat.add_sub_cancel] at h₀
    linarith only [h₀, h₁]

private theorem weighted_prev_pos {M p v e : ℕ} (hp : 1 ≤ p) (hv : M < v)
    (he : e + 1 = M - p) {b l : ℝ} (hb : b ∈ Icc 0 1) {Y : Word}
    (hG : SmoothedOrder b l (pathCorrection M b) (some Y))
    (hpost : SmoothedPost b l (pathCorrection M b) (some Y))
    (hwin : 0 < ∑ s ∈ Finset.range (e + 1), rectangleWeight M b (p + 1 + s) *
      tiltedRank l Y (v - s)) :
    0 < filteredCoeff b l (pathCorrection M b) (some Y) (v - (e + 1)) := by
  by_contra! hn
  apply hwin.not_ge
  apply Finset.sum_nonpos
  intro s hs
  have hse := Finset.mem_range.mp hs
  have hweight := rectangleWeight_nonneg (by omega : 2 ≤ p + 1 + s)
    (by omega : p + 1 + s ≤ M) hb
  apply mul_nonpos_of_nonneg_of_nonpos hweight
  rw [tiltedRank_of_pos l Y (by omega), sub_nonpos]
  have hA := filteredCoeff_nonpos_after hG (by omega : 2 ≤ v - (e + 1))
    (show v - (e + 1) ≤ v - s - 1 by omega) hn
  have hraw := hpost (v - s - 1) (by omega) hA
  rwa [show v - s - 1 + 1 = v - s by omega] at hraw

/-- A rate below the rectangle witness gives a positive test on one of the two right prefixes. -/
theorem rectangle_witness_positive {M p v : ℕ} (hM : 3 ≤ M) (hp : 1 ≤ p) (hv : M < v)
    {b l : ℝ} {Y : Word} (hb : b ∈ Icc 0 1) (hbl : b ≤ l) (hl : l < rectangleRate M b p Y v)
    (hY : Bounded M Y)
    (hG : SmoothedOrder b l (pathCorrection M b) (some Y))
    (hpost : SmoothedPost b l (pathCorrection M b) (some Y))
    (hpostM : SmoothedPost b l (pathCorrection M b) (some (Y ++ [M])))
    (hfirst : 0 ≤ filteredCoeff b l (pathCorrection M b) (some Y) 1) :
    0 < filteredCoeff b l (pathCorrection M b) (some Y) v ∨
      0 < filteredCoeff b l (pathCorrection M b) (some (Y ++ [M])) v := by
  have hRate := (hb.1.trans hbl).trans_lt hl
  obtain hr | ⟨hr, hden, hpM⟩ := rectangleRate_attains hp hb hRate
  · rw [← hr] at hl hRate
    obtain ⟨j, hj, _, hden, he⟩ | ⟨d, hd, hdM, hden, he⟩ := witnessRate_attains hRate
    · left
      have hraw : l * profile (some Y) (j - 1) < profile (some Y) j :=
        (lt_div_iff₀ hden).mp (hl.trans_eq he.symm)
      have htilt : 0 < tiltedRank l Y ((j - 1) + 1) := by
        rw [show j - 1 + 1 = j by omega, tiltedRank_of_pos l Y (by omega), sub_pos]
        exact hraw
      exact filteredCoeff_pos_before hG (by omega) (by omega)
        (filtered_prev_pos_of_tiltedRank hpost (by omega) htilt)
    · have hwin : 0 < ∑ s ∈ Finset.range d, tiltedRank l Y (v - s) := by
        rw [tiltedRank_window_eq (hdM.trans hv.le), sub_pos]
        exact (lt_div_iff₀ hden).mp (hl.trans_eq he.symm)
      by_cases hfull : d = M
      · subst d
        right
        exact filtered_prev_pos_of_tiltedRank hpostM (by omega)
          (by rwa [tiltedRank_end_window (by omega) hv hY])
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      obtain ⟨hden', hf⟩ := maximizingWindow_first_step hv hd hdM he hden
      have hraw := (mul_lt_mul_of_pos_right hl hden').trans_le hf
      have hprev : 0 < filteredCoeff b l (pathCorrection M b) (some Y) (v - (e + 1)) := by
        apply filtered_prev_pos_of_tiltedRank hpost (by omega)
        rw [tiltedRank_of_pos l Y (by omega), Nat.add_sub_cancel, sub_pos]
        exact hraw
      exact positive_end_test_of_weightedWindow (by omega) hv hdM hb hY hG hfirst hprev
        (w := fun _ => 1) zero_le_one zero_le_one (sub_nonneg.mpr hb.2)
        (by simp) (by simpa only [one_mul] using hwin)
  · have hden' : 0 < M - p := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hden'.ne'
    let w := fun s => rectangleWeight M b (p + 1 + s)
    have hwin : 0 < ∑ s ∈ Finset.range (e + 1), w s * tiltedRank l Y (v - s) := by
      unfold w
      rw [show e + 1 = M - p by omega, weightedWindow_tilt_eq (by omega), sub_pos]
      exact (lt_div_iff₀ hden).mp (hl.trans_eq hr.symm)
    have hprev := weighted_prev_pos hp hv he.symm hb hG hpost hwin
    have hw₀ : 0 ≤ w 0 := rectangleWeight_nonneg (by omega) (by omega) hb
    have hwe : 0 ≤ w e := rectangleWeight_nonneg (by omega) (by omega) hb
    have hδ : 0 ≤ pathDelta b := by linarith only [(pathDelta_bounds hb).1]
    have hc := add_nonneg (sub_nonneg.mpr hb.2)
      (mul_nonneg hδ (pathCorrection_nonneg (by omega : 2 ≤ M) hb))
    have hw (s : ℕ) (hs : s < e) : w (s + 1) - b * w s =
        1 - b + pathDelta b * pathCorrection M b := by
      unfold w
      rw [show p + 1 + (s + 1) = (p + 1 + s) + 1 by omega]
      exact rectangleWeight_affine_step (by omega) (by omega) b
    exact positive_end_test_of_weightedWindow (by omega) hv (by omega) hb hY hG hfirst hprev
      hw₀ hwe hc hw hwin

end Vatter
