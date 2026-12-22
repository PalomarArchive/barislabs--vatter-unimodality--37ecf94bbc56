module

public import RectangleCore

/-! The finite-kernel rectangle and the coefficients in its weighted row. -/

@[expose] public section


namespace Vatter

open PowerSeries Set
noncomputable section

theorem coeff_kernel_of_pos (M : ℕ) {i : ℕ} (hi : 0 < i) :
    coeff i (kernel M) = if i ≤ M then 1 else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [coeff_kernel_succ]
  rfl

theorem coeff_through_mul_reverse (B F : PowerSeries ℝ) (p v : ℕ) :
    coeff (p + v + 1) (through B v * F) =
      ∑ s ∈ Finset.range (v + 1), coeff (v - s) B * coeff (p + 1 + s) F := by
  rw [coeff_through_mul_range _ _ (by omega), ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro s hs
  have h := Finset.mem_range.mp hs
  simp only [Nat.add_sub_cancel]
  rw [show p + v + 1 - (v - s) = p + 1 + s by omega]

/-- Each row of the finite-kernel rectangle is a terminal unweighted window. -/
theorem coeff_kernel_rectangle (M p v : ℕ) (A B : PowerSeries ℝ) (hv : M ≤ v) :
    coeff (p + v + 1) (through B v * (kernel M * through A p)) =
      ∑ i ∈ Finset.range (p + 1), coeff i A *
        ∑ s ∈ Finset.range (M - (p - i)), coeff (v - s) B := by
  rw [coeff_through_mul_reverse, mul_comm (kernel M) (through A p)]
  have hc (s : ℕ) : coeff (p + 1 + s) (through A p * kernel M) =
      ∑ i ∈ Finset.range (p + 1), coeff i A * coeff (p + 1 + s - i) (kernel M) :=
    coeff_through_mul_range _ _ (by omega)
  simp only [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hip : i ≤ p := by have := Finset.mem_range.mp hi; omega
  rw [← Finset.sum_subset (Finset.range_mono (by omega : M - (p - i) ≤ v + 1))]
  · apply Finset.sum_congr rfl
    intro s hs
    have h := Finset.mem_range.mp hs
    rw [coeff_kernel_of_pos M (by omega), ite_eq_left (by omega), mul_one, mul_comm]
  · intro s _ hs
    have h : M - (p - i) ≤ s := by simpa using hs
    rw [coeff_kernel_of_pos M (by omega), ite_eq_right (by omega), mul_zero, mul_zero]

/-- The weighted row combines the degree-zero left test with the residual. -/
def rectangleWeight (M : ℕ) (b : ℝ) (i : ℕ) : ℝ :=
  1 + pathCorrection M b + coeff i (filterResidual M b (pathRate b))

theorem path_rectangle_rest_rows {M p v : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    (hv : M ≤ v) (l : ℝ) (H Y : Word) :
    pathRectangleRest M b l H Y p v =
      (∑ i ∈ Finset.range p, pathCoeff M b (some H) (i + 1) *
        ∑ s ∈ Finset.range (M - (p - (i + 1))), tiltedRank l Y (v - s)) +
      (∑ s ∈ Finset.range (M - p), rectangleWeight M b (p + 1 + s) * tiltedRank l Y (v - s)) := by
  rw [pathRectangleRest, mul_add, map_add, coeff_through_mul_reverse,
    coeff_kernel_rectangle M p v _ _ hv]
  let row := fun i => pathCoeff M b (some H) i *
    ∑ s ∈ Finset.range (M - (p - i)), tiltedRank l Y (v - s)
  change _ + ∑ i ∈ Finset.range (p + 1), row i = _
  rw [Finset.sum_range_succ' (f := row)]
  have htrim : (∑ s ∈ Finset.range (v + 1), tiltedRank l Y (v - s) *
      coeff (p + 1 + s) (filterResidual M b (pathRate b))) =
      ∑ s ∈ Finset.range (M - p), tiltedRank l Y (v - s) *
        coeff (p + 1 + s) (filterResidual M b (pathRate b)) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro s _ hs
    have h : M - p ≤ s := by simpa using hs
    rw [coeff_filterResidual_tail hM hb (by omega), mul_zero]
  change (∑ s ∈ Finset.range (v + 1), tiltedRank l Y (v - s) * _) +
    ((∑ i ∈ Finset.range p, pathCoeff M b (some H) (i + 1) *
      ∑ s ∈ Finset.range (M - (p - (i + 1))), tiltedRank l Y (v - s)) +
      pathCoeff M b (some H) 0 * ∑ s ∈ Finset.range (M - p), tiltedRank l Y (v - s)) = _
  rw [htrim]
  have hw : (∑ s ∈ Finset.range (M - p), tiltedRank l Y (v - s) *
        coeff (p + 1 + s) (filterResidual M b (pathRate b))) +
      pathCoeff M b (some H) 0 * (∑ s ∈ Finset.range (M - p), tiltedRank l Y (v - s)) =
      ∑ s ∈ Finset.range (M - p), rectangleWeight M b (p + 1 + s) * tiltedRank l Y (v - s) := by
    simp only [pathCoeff, filteredCoeff_zero, profile_zero, Finset.mul_sum, rectangleWeight,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [← hw]
  ring

private theorem tilt_correctionSeries (M : ℕ) (b : ℝ) :
    tiltFactor b * correctionSeries M b = 1 - C (pathCorrection M b) * kernel M := by
  rw [correctionSeries, ← mul_assoc, tilt_geomSeries, one_mul]

theorem correctionSeries_const (M : ℕ) (b : ℝ) :
    coeff 0 (correctionSeries M b) = 1 + pathCorrection M b := by
  have h := congrArg (coeff (R := ℝ) 0) (tilt_correctionSeries M b)
  simp only [coeff_tilt_zero, map_sub, coeff_zero_one, coeff_C_mul, coeff_kernel_zero,
    mul_neg, mul_one, sub_neg_eq_add] at h
  exact h

theorem correctionSeries_before_cap_step {M n : ℕ} (hn : n < M) (b : ℝ) :
    coeff (n + 1) (correctionSeries M b) =
      b * coeff n (correctionSeries M b) - pathCorrection M b := by
  have h := congrArg (coeff (R := ℝ) (n + 1)) (tilt_correctionSeries M b)
  simp only [coeff_tilt_succ, map_sub, coeff_one, Nat.succ_ne_zero, ite_false, coeff_C_mul,
    coeff_kernel_succ, ite_eq_left hn, mul_one, zero_sub] at h
  linarith only [h]

theorem rectangleWeight_eq {M i : ℕ} (hi : 0 < i) (hiM : i ≤ M) (b : ℝ) :
    rectangleWeight M b i = 1 - pathDelta b * coeff (i - 1) (correctionSeries M b) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [rectangleWeight, filterResidual, coeff_tilt_succ,
    correctionSeries_before_cap_step (by omega), pathDelta, Nat.succ_sub_one]
  ring

private theorem correctionSeries_down {M n : ℕ} (hM : 2 ≤ M) (hn : n < M)
    {b : ℝ} (hb : b ∈ Icc 0 1) :
    coeff (n + 1) (correctionSeries M b) ≤ coeff n (correctionSeries M b) := by
  rw [correctionSeries_before_cap_step hn]
  have h₁ := mul_le_of_le_one_left (coeff_correctionSeries_nonneg hM hb n) hb.2
  linarith only [h₁, pathCorrection_nonneg hM hb]

private theorem correctionSeries_at_one_le (M : ℕ) (hM : 0 < M) {b : ℝ} (hb : b ∈ Icc 0 1)
    (hγ : 0 ≤ pathCorrection M b) : coeff 1 (correctionSeries M b) ≤ 1 := by
  rw [correctionSeries_before_cap_step hM, correctionSeries_const]
  have h := mul_le_of_le_one_left (show 0 ≤ 1 + pathCorrection M b by linarith) hb.2
  linarith only [h]

theorem rectangleWeight_nonneg {M i : ℕ} (hi : 2 ≤ i) (hiM : i ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1) :
    0 ≤ rectangleWeight M b i := by
  have hM : 2 ≤ M := hi.trans hiM
  have hz (n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) :
      coeff n (correctionSeries M b) ≤ 1 := by
    induction hn with
    | refl => exact correctionSeries_at_one_le M (by omega) hb (pathCorrection_nonneg hM hb)
    | step _ ih => exact (correctionSeries_down hM (by omega) hb).trans (ih (by omega))
  rw [rectangleWeight_eq (by omega) hiM, sub_nonneg]
  have hδ : 0 ≤ pathDelta b := by linarith only [(pathDelta_bounds hb).1]
  exact (mul_le_mul_of_nonneg_left (hz (i - 1) (by omega) (by omega)) hδ).trans
    (by simpa using (pathDelta_bounds hb).2)

theorem rectangleWeight_step {M i : ℕ} (hi : 2 ≤ i) (hiM : i < M) {b : ℝ} (hb : b ∈ Icc 0 1) :
    rectangleWeight M b i ≤ rectangleWeight M b (i + 1) := by
  rw [rectangleWeight_eq (by omega : 0 < i) (by omega),
    rectangleWeight_eq (by omega : 0 < i + 1) (by omega), Nat.add_sub_cancel]
  have h := correctionSeries_down (by omega : 2 ≤ M) (by omega : i - 1 < M) hb
  rw [show i - 1 + 1 = i by omega] at h
  have hδ : 0 ≤ pathDelta b := by linarith only [(pathDelta_bounds hb).1]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h hδ) _

theorem rectangleWeight_affine_step {M i : ℕ} (hi : 2 ≤ i) (hiM : i < M) (b : ℝ) :
    rectangleWeight M b (i + 1) - b * rectangleWeight M b i =
      1 - b + pathDelta b * pathCorrection M b := by
  rw [rectangleWeight_eq (by omega : 0 < i) (by omega),
    rectangleWeight_eq (by omega : 0 < i + 1) (by omega), Nat.add_sub_cancel]
  have h := correctionSeries_before_cap_step (M := M) (n := i - 1) (by omega) b
  rw [show i - 1 + 1 = i by omega] at h
  rw [h]
  ring

end

end Vatter
