module

public import AuxiliaryGain
public import GainAssembly

/-! The transported signs in Section 7.1, including the endpoint of the cutoff. -/

@[expose] public section


namespace Vatter

open Set VatterGain VatterSigns VatterExpansion

private theorem pathRate_strict_step {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    pathRate u < pathRate v := by
  unfold pathRate path
  nlinarith only [huv, mul_nonneg (sub_nonneg.mpr huv.le) (add_nonneg hu (hu.trans huv.le))]

/-- Strict negativity persists somewhere to the left, even at the right endpoint. -/
private theorem exists_left_negative {f : ℝ → ℝ} {a b z : ℝ} (hcont : ContinuousOn f (Icc a b))
    (hz : z ∈ Icc a b) (ha : a < z) (hneg : f z < 0) :
    ∃ u ∈ Icc a b, u < z ∧ f u < 0 := by
  by_cases h0 : f a < 0
  · exact ⟨a, ⟨le_rfl, hz.1.trans hz.2⟩, ha, h0⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hz.1
    (hcont.mono (Icc_subset_Icc_right hz.2))
    (show f z / 2 ∈ Icc (f z) (f a) from ⟨by linarith, by linarith⟩)
  refine ⟨u, ⟨hu.1, hu.2.trans hz.2⟩, hu.2.lt_of_ne ?_, by linarith⟩
  rintro rfl
  linarith

theorem pathCorrection_pole_one (M : ℕ) : pathCorrection M 1 = auxiliaryCorrection M := by
  have hs : bracket 1 M = M := by rw [bracket_eq_sum]; simp
  rw [pathCorrection, auxiliaryCorrection, hs, one_pow]

/-- A raw witness at or above the final rate forces all earlier filtered ranks to be nonnegative. -/
theorem gain_filtered_nonneg_of_witness {M k r : ℕ} (hM : 3 ≤ M) (hk : 2 ≤ k) (hkr : k ≤ r - 1)
    {Y : Word} (hYp : PositiveHost Y) (hY : Bounded M Y) {z l : ℝ}
    (hz : z ∈ Icc 0 1) (hl : 1 < l) (hlc : l ≤ auxiliaryCutoff M)
    (hbranch : l = pathRate z ∨ z = 1)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, SmoothedOrder u (pathRate u) (pathCorrection M u) (some Y))
    (hden : 0 < profile (some Y) (r - 1))
    (hraw : l * profile (some Y) (r - 1) ≤ profile (some Y) r) :
    0 ≤ filteredCoeff z l (pathCorrection M z) (some Y) k := by
  by_contra! hneg
  have hr : r - 1 + 1 = r := by omega
  obtain rfl | rfl := hbranch
  · have hzpos : 0 < z := by
      by_contra! hh
      have he := le_antisymm hh hz.1
      rw [he, pathRate_zero] at hl
      exact hl.false
    obtain ⟨u, hu, huz, hun⟩ := exists_left_negative
      (continuousOn_pathCoeff (by omega : 2 ≤ M) (some Y) k) hz hzpos hneg
    have hn := filteredCoeff_nonpos_after (hG u hu) hk hkr hun.le
    have hup := path_smoothedPost (by omega : 2 ≤ M) hG hu (r - 1) (by omega) hn
    rw [hr] at hup
    exact ((mul_lt_mul_of_pos_right (pathRate_strict_step hu.1 huz) hden).trans_le hraw).not_ge hup
  · rw [pathCorrection_pole_one] at hneg
    have hcont : Continuous fun u => auxiliaryCoeff M u (some Y) k :=
      continuous_filteredCoeff continuous_const continuous_id continuous_const (some Y) k
    obtain ⟨u, hu, hul, hun⟩ := exists_left_negative hcont.continuousOn
      (show l ∈ Icc (1 : ℝ) (auxiliaryCutoff M) from ⟨hl.le, hlc⟩) hl hneg
    have hu₁ : 1 < u := by
      by_contra! h
      have he := le_antisymm h hu.1
      rw [he, auxiliaryCoeff_formula _ _ _ (by omega)] at hun
      simp at hun
      exact hun.not_ge (profile_nonneg Y _)
    have hgu := auxiliaryPoleOne_order hM hu₁ hu.2 hYp hY
    have hn := filteredCoeff_nonpos_after hgu hk hkr hun.le
    have hup := auxiliaryPoleOne_decay hM hu₁ hu.2 hYp hY (r - 1) (by omega) hn
    have hstep := auxiliaryCoeff_step M u (some Y) (show 0 < r - 1 by omega)
    rw [hr] at hup hstep
    have hdiff := (mul_lt_mul_of_pos_right hul hden).trans_le hraw
    linarith only [hup, hstep, hdiff]

theorem gain_rankOne_nonneg {M : ℕ} (hM : 6 ≤ M) {Y : Word} (hY : 0 < Y.sum) {z l : ℝ}
    (hz : z ∈ Icc 0 1) (hl : 1 < l) (hlc : l ≤ auxiliaryCutoff M)
    (hbranch : l = pathRate z ∨ z = 1) :
    0 ≤ filteredCoeff z l (pathCorrection M z) (some Y) 1 := by
  obtain rfl | rfl := hbranch
  · exact pathCoeff_one_nonneg (by omega) hz hY
  · rw [pathCorrection_pole_one]
    exact (auxiliaryCoeff_one_pos hM hl hlc hY).le

end Vatter
