module

public import RectangleRest

/-! The weighted window and the rate used in the coefficient rectangle. -/

@[expose] public section


namespace Vatter

open Set
noncomputable section

def weightedWitnessSum (M : ℕ) (b : ℝ) (p : ℕ) (Y : Word) (v : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (M - p), rectangleWeight M b (p + 1 + s) * profile (some Y) (v - s)

def weightedWitnessRate (M : ℕ) (b : ℝ) (p : ℕ) (Y : Word) (v : ℕ) : ℝ :=
  weightedWitnessSum M b p Y v / weightedWitnessSum M b p Y (v - 1)

def rectangleRate (M : ℕ) (b : ℝ) (p : ℕ) (Y : Word) (v : ℕ) : ℝ :=
  max (witnessRate M Y v) (weightedWitnessRate M b p Y v)

theorem witnessRate_le_rectangleRate (M : ℕ) (b : ℝ) (p : ℕ) (Y : Word) (v : ℕ) :
    witnessRate M Y v ≤ rectangleRate M b p Y v := le_max_left _ _

theorem weightedWitnessRate_le_rectangleRate (M : ℕ) (b : ℝ) (p : ℕ) (Y : Word) (v : ℕ) :
    weightedWitnessRate M b p Y v ≤ rectangleRate M b p Y v := le_max_right _ _

theorem rectangleRate_nonneg (M : ℕ) (b : ℝ) (p : ℕ) (Y : Word) (v : ℕ) :
    0 ≤ rectangleRate M b p Y v := (witnessRate_nonneg M Y v).trans (le_max_left _ _)

private theorem weight_term_nonneg {M p s : ℕ} (hp : 1 ≤ p) (hs : s < M - p) {b : ℝ}
    (hb : b ∈ Icc 0 1) : 0 ≤ rectangleWeight M b (p + 1 + s) :=
  rectangleWeight_nonneg (by omega) (by omega) hb

theorem weightedWitnessSum_nonneg {M p : ℕ} (hp : 1 ≤ p) {b : ℝ} (hb : b ∈ Icc 0 1)
    (Y : Word) (v : ℕ) : 0 ≤ weightedWitnessSum M b p Y v := by
  exact Finset.sum_nonneg fun s hs => mul_nonneg (weight_term_nonneg hp (Finset.mem_range.mp hs) hb)
    (profile_nonneg Y _)

theorem weightedWitnessSum_zero_of_prev_zero {M p v : ℕ} (hp : 1 ≤ p) (hv : M - p ≤ v)
    {b : ℝ} (hb : b ∈ Icc 0 1) {Y : Word} (h : weightedWitnessSum M b p Y (v - 1) = 0) :
    weightedWitnessSum M b p Y v = 0 := by
  unfold weightedWitnessSum
  apply Finset.sum_eq_zero
  intro s hs
  have hsd := Finset.mem_range.mp hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun r => rectangleWeight M b (p + 1 + r) * profile (some Y) (v - 1 - r))
    (fun r hr => mul_nonneg (weight_term_nonneg hp (Finset.mem_range.mp hr) hb)
      (profile_nonneg Y _))).mp h
  obtain hw | hz := mul_eq_zero.mp (hz s hs)
  · rw [hw, zero_mul]
  · have ht := (profile_eq_zero_iff Y _).mp hz
    rw [(profile_eq_zero_iff Y (v - s)).mpr (by omega), mul_zero]

theorem weightedWitnessRate_le_iff_mul {M p v : ℕ} (hp : 1 ≤ p) (hv : M - p ≤ v)
    {b : ℝ} (hb : b ∈ Icc 0 1) {Y : Word} {l : ℝ} (hl : 0 ≤ l) :
    weightedWitnessRate M b p Y v ≤ l ↔
      weightedWitnessSum M b p Y v ≤ l * weightedWitnessSum M b p Y (v - 1) := by
  have hden := weightedWitnessSum_nonneg (M := M) hp hb Y (v - 1)
  obtain hd | hd := hden.lt_or_eq
  · exact div_le_iff₀ hd
  · rw [weightedWitnessRate, ← hd,
      weightedWitnessSum_zero_of_prev_zero hp hv hb hd.symm, div_zero, mul_zero]
    simp [hl]

/-- A positive rate is achieved by the unweighted witness or by a genuine weighted window. -/
theorem rectangleRate_attains {M p v : ℕ} (hp : 1 ≤ p) {b : ℝ} (hb : b ∈ Icc 0 1) {Y : Word}
    (hl : 0 < rectangleRate M b p Y v) :
    witnessRate M Y v = rectangleRate M b p Y v ∨
      weightedWitnessRate M b p Y v = rectangleRate M b p Y v ∧
        0 < weightedWitnessSum M b p Y (v - 1) ∧ p < M := by
  unfold rectangleRate at hl ⊢
  obtain h | h := le_total (weightedWitnessRate M b p Y v) (witnessRate M Y v)
  · rw [max_eq_left h]
    exact Or.inl rfl
  · rw [max_eq_right h] at hl ⊢
    have hd := weightedWitnessSum_nonneg (M := M) hp hb Y (v - 1)
    have hd' : 0 < weightedWitnessSum M b p Y (v - 1) := by
      by_contra! h₀
      have hz := le_antisymm h₀ hd
      rw [weightedWitnessRate, hz, div_zero] at hl
      exact hl.false
    refine Or.inr ⟨rfl, hd', ?_⟩
    by_contra! h₀
    have hzero : M - p = 0 := by omega
    simp [weightedWitnessSum, hzero] at hd'

theorem weightedWitnessRate_le_pathRate {M p v : ℕ} (hM : 3 ≤ M) (hp : 1 ≤ p) (hv : M < v)
    {b : ℝ} (hb : b ∈ Icc 0 1) {Y : Word}
    (hpost : SmoothedPost b (pathRate b) (pathCorrection M b) (some Y))
    (hcut : p < M → pathCut M b Y < v - (M - p)) :
    weightedWitnessRate M b p Y v ≤ pathRate b := by
  have ht : 1 ≤ pathRate b := by simpa only [pathRate_zero] using
    (pathRate_mono (u := 0) le_rfl hb.1)
  have ht₀ : 0 ≤ pathRate b := zero_le_one.trans ht
  apply (weightedWitnessRate_le_iff_mul hp (by omega) hb ht₀).mpr
  unfold weightedWitnessSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  have hsd := Finset.mem_range.mp hs
  have hq := hcut (by omega)
  have hj : 3 ≤ v - s := by have := one_le_pathCut M b Y; omega
  have hh := ordinary_step_after_pathCut hM hb hpost hj (by omega)
  rw [show v - s - 1 = v - 1 - s by omega] at hh
  rw [mul_left_comm (pathRate b)]
  exact mul_le_mul_of_nonneg_left hh (weight_term_nonneg hp hsd hb)

theorem rectangleRate_eq_witnessRate_of_high {M p v : ℕ} {b : ℝ} {Y : Word}
    (h : pathRate b < rectangleRate M b p Y v)
    (hw : weightedWitnessRate M b p Y v ≤ pathRate b) :
    rectangleRate M b p Y v = witnessRate M Y v :=
  max_eq_left (le_of_not_gt fun hh => h.not_ge ((max_eq_right hh.le).trans_le hw))

theorem tiltedRank_window_eq {v d : ℕ} (hv : d ≤ v) (Y : Word) (l : ℝ) :
    ∑ s ∈ Finset.range d, tiltedRank l Y (v - s) =
      witnessWindowSum Y v d - l * witnessWindowSum Y (v - 1) d := by
  rw [← witnessWindowSum_tilt]
  apply Finset.sum_congr rfl
  intro s hs
  rw [tiltedRank_of_pos l Y (by have := Finset.mem_range.mp hs; omega)]

theorem weightedWindow_tilt_eq {M p v : ℕ} (hv : M - p ≤ v) (b l : ℝ) (Y : Word) :
    ∑ s ∈ Finset.range (M - p), rectangleWeight M b (p + 1 + s) * tiltedRank l Y (v - s) =
      weightedWitnessSum M b p Y v - l * weightedWitnessSum M b p Y (v - 1) := by
  unfold weightedWitnessSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [tiltedRank_of_pos l Y (by have := Finset.mem_range.mp hs; omega),
    show v - s - 1 = v - 1 - s by omega]
  ring

end

end Vatter
