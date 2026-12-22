module

public import FilterSplit
public import FilterPost
public import GainBand

/-! A change of geometric pole, with reverse coefficients padded by zero. -/

@[expose] public section


namespace VatterExpansion

open PowerSeries Vatter VatterSigns

noncomputable section

/-- Coefficients counted back from j, padded by zero beyond index j. -/
def back (j : ℕ) (F : PowerSeries ℝ) (i : ℕ) : ℝ :=
  if i ≤ j then coeff (j - i) F else 0

@[simp] theorem back_zero (j : ℕ) (F : PowerSeries ℝ) : back j F 0 = coeff j F := by
  simp [back]

theorem back_eq {j i : ℕ} (h : i ≤ j) (F : PowerSeries ℝ) :
    back j F i = coeff (j - i) F := ite_eq_left h

theorem back_nonneg {j i : ℕ} {F : PowerSeries ℝ}
    (h : ∀ n, 0 ≤ coeff n F) : 0 ≤ back j F i := by
  unfold back
  split_ifs
  · exact h _
  · exact le_rfl

theorem back_kernel (M j i : ℕ) (F : PowerSeries ℝ) :
    back j (kernel M * F) i =
      (∑ r ∈ Finset.range M, back j F (i + r + 1)) - back j F i := by
  by_cases hi : i ≤ j
  · rw [back_eq hi, kernel, sub_mul, Finset.sum_mul, map_sub, map_sum, one_mul, back_eq hi]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [coeff_X_pow_mul']
    by_cases hr : i + r + 1 ≤ j
    · rw [ite_eq_left (by omega), back_eq hr, show j - i - (r + 1) = j - (i + r + 1) by omega]
    · rw [ite_eq_right (by omega)]
      exact (ite_eq_right hr).symm
  · simp only [back, ite_eq_right hi]
    have hs : ∀ r : ℕ, ¬i + r + 1 ≤ j := fun r hr => hi (by omega)
    simp [hs]

/-- The factorisation of the two-pole filter, valid for any formal series. -/
theorem poleChange (F : PowerSeries ℝ) (b z l R : ℝ) :
    smoothFactor b R * F =
      tiltFactor l * (geomSeries z * F) +
      C (l - R - (z - b)) * X * (geomSeries z * F) +
      C ((z - b) * (R - b)) * X ^ 2 * (geomSeries b * (geomSeries z * F)) := by
  let L : PowerSeries ℝ := tiltFactor l + C (l - R - (z - b)) * X
  let Q : PowerSeries ℝ := C ((z - b) * (R - b)) * X ^ 2
  have he : tiltFactor R * tiltFactor z = tiltFactor b * L + Q := by
    simp only [L, Q, tiltFactor, map_sub, map_mul]
    ring
  calc
    smoothFactor b R * F =
        geomSeries b * ((tiltFactor R * tiltFactor z) * (geomSeries z * F)) := by
      unfold smoothFactor
      calc
        _ = geomSeries b * (tiltFactor R * ((tiltFactor z * geomSeries z) * F)) := by
          rw [tilt_geomSeries, one_mul]
          ring
        _ = _ := by ring
    _ = _ := by
      rw [he]
      have hb : geomSeries b * tiltFactor b = 1 := by rw [mul_comm, tilt_geomSeries]
      calc
        _ = (geomSeries b * tiltFactor b) * L * (geomSeries z * F) +
            Q * (geomSeries b * (geomSeries z * F)) := by ring
        _ = _ := by rw [hb, one_mul]; dsimp [L, Q]; ring

/-- The scalar form keeps exactly the indices covered by the convolution. -/
theorem coeffPoleChange (F : PowerSeries ℝ) (b z l R : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    coeff j (smoothFactor b R * F) =
      coeff j (tiltFactor l * (geomSeries z * F)) +
      (l - R - (z - b)) * back j (geomSeries z * F) 1 +
      (z - b) * (R - b) * (∑ r ∈ Finset.range (j - 1),
        b ^ r * back j (geomSeries z * F) (r + 2)) := by
  rw [poleChange F b z l R, map_add, map_add]
  simp only [mul_assoc, coeff_C_mul]
  have hx : coeff j (X * (geomSeries z * F)) = coeff (j - 1) (geomSeries z * F) := by
    simpa only [pow_one, ite_eq_left (show 1 ≤ j by omega)] using
      coeff_X_pow_mul' (geomSeries z * F) 1 j
  rw [back_eq (show 1 ≤ j by omega), hx]
  rw [coeff_X_pow_mul', ite_eq_left hj, coeff_mul_range (j - 2),
    show j - 2 + 1 = j - 1 by omega]
  congr 3
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.mem_range.mp hr
  rw [coeff_geomSeries, back_eq (show r + 2 ≤ j by omega),
    show j - 2 - r = j - (r + 2) by omega]

/-- F plus the constant correction, expanded at the higher pole. -/
def source (M : ℕ) (z : ℝ) (Y : Word) : PowerSeries ℝ :=
  geomSeries z * (hostSeries Y + C (pathCorrection M z))

def revA (M j : ℕ) (z l : ℝ) (Y : Word) (i : ℕ) : ℝ :=
  back j (source M z Y) i - l * back j (source M z Y) (i + 1)

def revB (j : ℕ) (l : ℝ) (Y : Word) (i : ℕ) : ℝ :=
  back j (hostSeries Y) i - l * back j (hostSeries Y) (i + 1)

def revW (M j : ℕ) (z : ℝ) (Y : Word) (i : ℕ) : ℝ :=
  back j (geomSeries z * gain M Y) i

theorem revA_eq_filter {M j i : ℕ} (z l : ℝ) (Y : Word) (hi : i < j) :
    revA M j z l Y i = back j (filteredSeries z l (pathCorrection M z) (some Y)) i := by
  have h : j - i = (j - (i + 1)) + 1 := by omega
  unfold revA
  rw [back_eq (show i ≤ j by omega), back_eq (show i + 1 ≤ j by omega),
    back_eq (show i ≤ j by omega), h, filteredSeries, smoothFactor, optionSeries_some, mul_assoc,
    coeff_tilt_succ]
  rfl

/-- Bridge the backward filtered ranks to the test API used to construct witnesses. -/
theorem revA_eq_filteredCoeff {M j i : ℕ} (z l : ℝ) (Y : Word) (hi : i < j) :
    revA M j z l Y i = filteredCoeff z l (pathCorrection M z) (some Y) (j - i) := by
  rw [revA_eq_filter z l Y hi, back_eq hi.le]
  rfl

/-- Bridge the unfiltered backward ranks to the ordinary coefficients. -/
theorem revB_eq_profile {j i : ℕ} (l : ℝ) (Y : Word) (hi : i < j) :
    revB j l Y i = profile (some Y) (j - i) - l * profile (some Y) (j - (i + 1)) := by
  unfold revB
  rw [back_eq hi.le, back_eq (show i + 1 ≤ j by omega), coeff_hostSeries, coeff_hostSeries]

/-- The ordinary coefficient signs are the consecutive differences of the filtered signs. -/
theorem revB_eq {M j : ℕ} (z l : ℝ) (Y : Word) {i : ℕ} (hi : i + 1 < j) :
    revB j l Y i = revA M j z l Y i - z * revA M j z l Y (i + 1) := by
  rw [revB_eq_profile l Y (by omega), revA_eq_filteredCoeff z l Y (by omega),
    revA_eq_filteredCoeff z l Y hi, show j - i = (j - (i + 1)) + 1 by omega]
  symm
  simpa only [ite_eq_right (show j - (i + 1) ≠ 0 by omega), add_zero] using
    filteredCoeff_succ_sub z l (pathCorrection M z) (some Y) (j - (i + 1))

theorem revW_expand (M j : ℕ) (z : ℝ) (Y : Word) (i : ℕ) :
    revW M j z Y i = (∑ r ∈ Finset.range M, back j (source M z Y) (i + r + 1)) -
      back j (source M z Y) i + back j (correctionSeries M z) i := by
  have he : geomSeries z * gain M Y = kernel M * source M z Y + correctionSeries M z := by
    unfold gain source correctionSeries
    ring
  unfold revW
  rw [he]
  by_cases hi : i ≤ j
  · simpa only [back_eq hi, map_add] using
      congrArg (· + back j (correctionSeries M z) i) (back_kernel M j i (source M z Y))
  · have hs : ∀ r : ℕ, ¬i + r + 1 ≤ j := fun r hr => hi (by omega)
    simp [back, hi, hs]

/-- L in the first pole change, with its residual absent. -/
theorem reverseLead {M j : ℕ} {z : ℝ} (l : ℝ) (Y : Word)
    (hM : 2 ≤ M) (hj : M < j) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    coeff j (tiltFactor l * (geomSeries z * gain M Y)) =
      (∑ i ∈ Finset.range M, revA M j z l Y (i + 1)) - revA M j z l Y 0 := by
  rw [← mul_assoc, ← smoothFactor, filter_gain]
  rw [map_add, coeff_filterResidual_tail hM hz hj, zero_add]
  rw [← back_zero j (kernel M * filteredSeries z l (pathCorrection M z) (some Y)),
    back_kernel]
  simp only [Nat.zero_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [revA_eq_filter z l Y (by omega)]
  · rw [revA_eq_filter z l Y (by omega)]

end

end VatterExpansion

#print axioms VatterExpansion.poleChange
#print axioms VatterExpansion.coeffPoleChange
#print axioms VatterExpansion.revB_eq
#print axioms VatterExpansion.revW_expand
#print axioms VatterExpansion.reverseLead

#print axioms VatterExpansion.revA_eq_filteredCoeff
#print axioms VatterExpansion.revB_eq_profile
