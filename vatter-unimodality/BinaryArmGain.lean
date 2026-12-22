module

public import BinaryArmRate
public import GainTruncation
public import UnrestrictedBinaryTest

/-! The smoothed binary gain at the ternary ceiling. -/

@[expose] public section


namespace VatterBinaryArm

open PowerSeries Set Vatter VatterSigns VatterExpansion

noncomputable section

theorem tilt_coeff {F : PowerSeries ℝ} {r : ℝ} {i : ℕ} (hi : 0 < i) :
    coeff i (tiltFactor r * F) = coeff i F - r * coeff (i-1) F := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [coeff_tilt_succ, Nat.succ_sub_one]

/-- The binary component of the gain has nonnegative ordinary differences. -/
theorem binary_component_nonnegative {Y : Word} {v i : ℕ} (hY : IsBinary Y)
    (hv : 4 ≤ v) (hsup : v ≤ Y.sum) (hi : i ≤ v) :
    0 ≤ coeff i (tiltFactor (witnessRate 3 Y v) * gain 2 Y) := by
  obtain ⟨s, hs⟩ := exists_firstDeficit Y hY
  let l := witnessRate 3 Y v
  let P := fun n => coeff n (gain 2 Y)
  have hlead := (firstDeficit_iff_leading hY s).mp hs
  by_cases hi₀ : i = 0
  · subst i
    simp
  rw [tilt_coeff (by omega : 0 < i), sub_nonneg]
  change l * P (i-1) ≤ P i
  by_cases his : i ≤ s
  · have hh := hlead.1 (i-1) (by omega)
    change P (i-1) = 0 at hh
    rw [hh, mul_zero]
    exact coeff_binary_gain_nonneg Y hY i
  · have hsv : s < v := by omega
    by_cases hvi : i = v
    · subst i
      have hw := full_window_tilts (binary_full_window hY hs hv hsv hsup) hv hsup
      have he := tilt_gain_pair Y l (v-2)
      rw [show v-2+2=v by omega, show v-2+1=v-1 by omega,
        tilt_coeff (by omega : 0<v)] at he
      change P v - l * P (v-1) =
        binaryTilt Y l (v-2) + binaryTilt Y l (v-1) - binaryTilt Y l v at he
      change binaryTilt Y l v + binaryTilt Y l (v-1) + binaryTilt Y l (v-2) = 0 ∧
        binaryTilt Y l v ≤ 0 at hw
      linarith only [he, hw.1, hw.2]
    · let r := binaryRatio Y (i-1)
      have hs2 := firstDeficit_ge_two hs (by omega)
      have ht := binary_after_deficit Y hY s hs
      have hr := binaryRatio_nonneg Y (i-1)
      have hf : binaryTilt Y r i ≤ 0 := (binaryTilt_nonpos_iff hr (by omega)).mpr
        (ht.le (by omega) (by omega))
      have hb (k : ℕ) (hk : i-2 ≤ k) (hk' : k ≤ i-1) : 0 ≤ binaryTilt Y r k := by
        rw [tilt_of_positive (by omega : 0 < k), sub_nonneg]
        exact (le_div_iff₀ ((profile_pos_iff Y (k-1)).mpr (by omega))).mp
          (ht.le (by omega) hk')
      have hlr : l ≤ r := binary_earlier_ratio hY hs hv hsv hsup (by omega) (by omega)
      refine (mul_le_mul_of_nonneg_right hlr (coeff_binary_gain_nonneg Y hY (i-1))).trans ?_
      apply sub_nonneg.mp
      change 0 ≤ coeff i (gain 2 Y) - r * coeff (i-1) (gain 2 Y)
      rw [← tilt_coeff (by omega : 0 < i)]
      have he := tilt_gain_pair Y r (i-2)
      rw [show i-2+2=i by omega, show i-2+1=i-1 by omega] at he
      rw [he]
      exact sub_nonneg.mpr (hf.trans (add_nonneg (hb _ le_rfl (by omega)) (hb _ (by omega) le_rfl)))

private theorem kernel_gain_three (Y : Word) : gain 3 Y = gain 2 Y + X ^ 3 * hostSeries Y := by
  rw [gain, gain, kernel, kernel, Finset.sum_range_succ]
  ring

def smoothedWord (b r : ℝ) (Y : Word) (i : ℕ) : ℝ :=
  coeff i (smoothFactor b r * hostSeries Y)

@[simp] theorem smoothedWord_zero (b r : ℝ) (Y : Word) : smoothedWord b r Y 0 = 1 := by
  simp [smoothedWord, coeff_mul_range]

theorem smoothedWord_step (b r : ℝ) (Y : Word) {i : ℕ} (hi : 0 < i) :
    smoothedWord b r Y i = binaryTilt Y r i + b * smoothedWord b r Y (i-1) := by
  have h : tiltFactor b * (smoothFactor b r * hostSeries Y) = tiltFactor r * hostSeries Y := by
    rw [← mul_assoc, tilt_smoothFactor]
  have he := congrArg (coeff (R := ℝ) i) h
  rw [tilt_coeff hi] at he
  change smoothedWord b r Y i - b * smoothedWord b r Y (i-1) =
    binaryTilt Y r i at he
  linarith only [he]

theorem smoothedWord_anti {b : ℝ} (hb : 0 ≤ b) (Y : Word) (i : ℕ) :
    Antitone fun r => smoothedWord b r Y i := by
  intro u r h
  cases i with
  | zero => simp
  | succ i =>
      change coeff (i+1) (tiltFactor r * geomSeries b * hostSeries Y) ≤
        coeff (i+1) (tiltFactor u * geomSeries b * hostSeries Y)
      rw [mul_assoc, mul_assoc, coeff_tilt_succ, coeff_tilt_succ]
      have hp : 0 ≤ coeff i (geomSeries b * hostSeries Y) :=
        nonnegative_mul (nonnegative_geom hb) (fun n => by
          rw [coeff_hostSeries]
          exact profile_nonneg Y n) i
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right h hp) _

theorem ternary_from_binary_components {Y : Word} {b r : ℝ} {j : ℕ} (hb : 0 ≤ b)
    (h2 : ∀ i ≤ j, 0 ≤ coeff i (tiltFactor r * gain 2 Y))
    (h3 : 3 ≤ j → 0 ≤ smoothedWord b r Y (j-3)) :
    0 ≤ appliedGainCoeff 3 b r Y j := by
  rw [appliedGainCoeff, kernel_gain_three, mul_add,
    show smoothFactor b r * (X ^ 3 * hostSeries Y) =
      X ^ 3 * (smoothFactor b r * hostSeries Y) by ring, map_add, coeff_X_pow_mul']
  apply add_nonneg
  · rw [show smoothFactor b r * gain 2 Y =
        geomSeries b * (tiltFactor r * gain 2 Y) by unfold smoothFactor; ring, coeff_mul_range]
    apply Finset.sum_nonneg
    intro n _
    rw [coeff_geomSeries]
    exact mul_nonneg (pow_nonneg hb _) (h2 _ (by omega))
  · split_ifs with h
    · exact h3 h
    · exact le_rfl

end

end VatterBinaryArm

#print axioms VatterBinaryArm.binary_component_nonnegative
#print axioms VatterBinaryArm.ternary_from_binary_components

