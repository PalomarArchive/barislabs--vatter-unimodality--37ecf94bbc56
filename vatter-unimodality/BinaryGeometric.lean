module

public import UnrestrictedBinaryTest

/-!
# Binary geometric comparison at ceiling three

Transfer from the unrestricted sequence through the first deficit.
Cassini controls the boundary, and the ordinary ratio theorem handles the
remainder of the support.
-/

@[expose] public section


namespace Vatter

open Set

private theorem binary_pathRate_ge_one {b : ℝ} (hb : 0 ≤ b) : 1 ≤ pathRate b := by
  have h := pathRate_mono (by norm_num : (0 : ℝ) ≤ 0) hb
  simpa only [pathRate_zero] using h

theorem binary_path_step (H : Word) (b : ℝ) {i : ℕ} (hi : 0 < i) :
    pathCoeff 3 b (some H) (i+1) =
      b * pathCoeff 3 b (some H) i + binaryTilt H (pathRate b) (i+1) := by
  rw [binaryTilt_succ]
  exact filteredCoeff_step b (pathRate b) (pathCorrection 3 b) (some H) hi

/-- Algebraic transfer of the boundary step at the first missing word. -/
theorem binary_firstDeficit_test_boundary {H : Word} {q : ℕ} (hq : FirstDeficit H q)
    (hq3 : 3 ≤ q) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (h : pathCoeff 3 b (some H) (q-1) ≤ 0) : binaryTilt H (pathRate b) q ≤ 0 := by
  have ha := actual_free_test_eq hq (i := q-1) (by omega) b
  have hh : freeBinaryCoeff b (q-1) ≤ 0 := ha ▸ h
  have hk := freeBinary_two_ahead_raw hb (i := q-1) (by omega) hh
  rw [show q-1+3 = q+2 by omega, show q-1+2 = q+1 by omega] at hk
  have hr : binaryFib (q+2) / binaryFib (q+1) ≤ pathRate b :=
    (div_le_iff₀ (binaryFib_pos (by omega))).mpr hk
  have hr0 : 0 ≤ pathRate b := zero_le_one.trans (binary_pathRate_ge_one hb.1)
  exact (binaryTilt_nonpos_iff hr0 (by omega)).mpr
    ((firstDeficit_ratio hq (by omega)).2.trans hr)

/-- Appendix A.2, including empty and constant binary profiles. -/
theorem binary_geometric (H : Word) (hH : IsBinary H) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) :
    SmoothedOrder b (pathRate b) (pathCorrection 3 b) (some H) := by
  intro i hi hnow
  change pathCoeff 3 b (some H) i ≤ 0 at hnow
  change pathCoeff 3 b (some H) (i+1) ≤ 0
  by_cases h0 : H.sum = 0
  · rw [binary_path_step H b (by omega), binaryTilt_succ,
      (profile_eq_zero_iff H i).mpr (by omega),
      (profile_eq_zero_iff H (i+1)).mpr (by omega)]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hb.1 hnow
  obtain ⟨q, hq⟩ := exists_firstDeficit H hH
  have hq2 := firstDeficit_ge_two hq (Nat.pos_of_ne_zero h0)
  by_cases hpre : i < q
  · have hnow' : freeBinaryCoeff b i ≤ 0 := (actual_free_test_eq hq hpre b) ▸ hnow
    have hnext := freeBinary_smoothed_order hb i hi hnow'
    by_cases hnext' : i+1 < q
    · rwa [actual_free_test_eq hq hnext' b]
    · have hqi : i+1 = q := by omega
      rw [hqi] at hnext ⊢
      exact (actual_free_test_le_at_deficit hq b).trans hnext
  · by_contra! hnext
    have hstep := binary_path_step H b (by omega : 0 < i)
    have hprod := mul_nonpos_of_nonneg_of_nonpos hb.1 hnow
    have hraw : 0 < binaryTilt H (pathRate b) (i+1) := by
      linarith only [hstep, hprod, hnext]
    have ht := binary_after_deficit H hH q hq
    have hr : 0 ≤ pathRate b := zero_le_one.trans (binary_pathRate_ge_one hb.1)
    have hpos (j : ℕ) (hj : q ≤ j) (hji : j ≤ i+1) :
        0 < binaryTilt H (pathRate b) j :=
      ht.tilt_pos hq2 (by omega) hji hr hraw
    have hbase : 0 ≤ pathCoeff 3 b (some H) (q-1) := by
      by_cases hq3 : 3 ≤ q
      · by_contra! hnegative
        exact (not_le_of_gt (hpos q le_rfl (by omega)))
          (binary_firstDeficit_test_boundary hq hq3 hb hnegative.le)
      · rw [show q-1 = 1 by omega]
        exact pathCoeff_one_nonneg (by decide : 3 ≤ 3) hb (Nat.pos_of_ne_zero h0)
    have hseq (k : ℕ) (hk : q+k ≤ i) : 0 < pathCoeff 3 b (some H) (q+k) := by
      induction k with
      | zero =>
          rw [show q+0 = (q-1)+1 by omega, binary_path_step H b (by omega),
            show q-1+1 = q by omega]
          exact add_pos_of_nonneg_of_pos (mul_nonneg hb.1 hbase)
            (hpos q le_rfl (by omega))
      | succ k ih =>
          rw [show q+(k+1) = q+k+1 by omega, binary_path_step H b (by omega)]
          exact add_pos_of_nonneg_of_pos (mul_nonneg hb.1 (ih (by omega)).le)
            (hpos (q+k+1) (by omega) (by omega))
    have hi' := hseq (i-q) (by omega)
    rw [show q+(i-q) = i by omega] at hi'
    exact (not_le_of_gt hi') hnow

end Vatter
