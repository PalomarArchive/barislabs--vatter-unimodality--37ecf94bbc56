module

public import GainScalars

/-! The two pole changes and the actual host's gain inequality. -/

@[expose] public section


namespace VatterExpansion

open PowerSeries Vatter VatterSigns VatterGain

noncomputable section

private theorem pathRate_ge {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1) : b ≤ pathRate b := by
  exact hb₁.trans (by simpa only [pathRate_zero] using pathRate_mono le_rfl hb)

private theorem testRate_ge (three solo : Bool) {p : GainParameters}
    (hDom : Domain three p) (hRate : pathRate p.b < 1 + p.c) :
    p.b ≤ testRate three solo p := by
  have ht := pathRate_ge hDom.b_nonneg (hDom.b_le_z.trans hDom.z_le_one)
  change p.b ≤ 1 + path p.b at ht
  change 1 + path p.b < 1 + p.c at hRate
  cases solo <;> cases three <;> simp only [testRate, Bool.false_eq_true, ite_false, ite_true] <;>
    linarith

private theorem corrected_host_nonnegative {M : ℕ} {Y : Word} {z : ℝ}
    (hM : 2 ≤ M) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    NonnegativeSeries (hostSeries Y + C (pathCorrection M z)) := by
  intro n
  simp only [map_add, coeff_hostSeries, coeff_C]
  exact add_nonneg (profile_nonneg Y n)
    (by split_ifs; exacts [pathCorrection_nonneg hM hz, le_rfl])

/-- The extra single-test inequality (7.5), with all discarded terms nonnegative. -/
theorem single_extra {M j : ℕ} {p : GainParameters} {Y : Word}
    (hM : 2 ≤ M) (hj : 4 ≤ j) (hb : 0 ≤ p.b) (hbz : p.b ≤ p.z) (hz : p.z ≤ 1)
    (hSingle : pathCoeff M p.b (some Y) j ≤ 0) :
    let u := back j (source M p.z Y)
    revA M j p.z (1 + p.c) Y 0 + beta p * u 1 +
      sigma p * (u 2 + p.b * u 3 + p.b ^ 2 * u 4) ≤ 0 := by
  dsimp only
  let F : PowerSeries ℝ := hostSeries Y + C (pathCorrection M p.z)
  let u := back j (source M p.z Y)
  let t := pathRate p.b
  let l := 1 + p.c
  have htz : 0 ≤ sigma p :=
    mul_nonneg (sub_nonneg.mpr hbz) (sub_nonneg.mpr (pathRate_ge hb (hbz.trans hz)))
  have hz' : p.z ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.trans hbz, hz⟩
  have hcc : coeff j (smoothFactor p.b t * F) ≤ 0 := by
    have hc := filteredCoeff_corr_antitone hb (pathRate_ge hb (hbz.trans hz))
      (correction_mono hM hb hbz hz) (some Y) (by omega : 0 < j)
    exact (show coeff j (smoothFactor p.b t * F) ≤ pathCoeff M p.b (some Y) j
      from hc).trans hSingle
  have hchange := coeffPoleChange F p.b p.z l t (j := j) (by omega)
  have hA0 : coeff j (tiltFactor l * (geomSeries p.z * F)) = revA M j p.z l Y 0 := by
    rw [revA_eq_filter _ _ _ (by omega : 0 < j), back_zero]
    unfold filteredSeries smoothFactor F
    rw [optionSeries_some, mul_assoc]
  have htr := truncate (j := j) (k := 3) hb hz'.1
    (corrected_host_nonnegative (Y := Y) hM hz') (by omega)
  change (∑ r ∈ Finset.range 3, p.b ^ r * u (r + 2)) ≤
    ∑ r ∈ Finset.range (j - 1), p.b ^ r * u (r + 2) at htr
  norm_num [Finset.sum_range_succ] at htr
  have hs := mul_le_mul_of_nonneg_left htr htz
  rw [hA0] at hchange
  change coeff j (smoothFactor p.b t * F) =
    revA M j p.z l Y 0 + beta p * u 1 +
      sigma p * ∑ r ∈ Finset.range (j - 1), p.b ^ r * u (r + 2) at hchange
  rw [hchange] at hcc
  linarith only [hs, hcc]

/-- The exact gain coefficient after changing to the higher pole. -/
theorem gain_reverse {M j : ℕ} (three solo : Bool) (p : GainParameters) (Y : Word)
    (hM : 2 ≤ M) (hj : M < j) (hz : p.z ∈ Set.Icc 0 1) :
    let W := revW M j p.z Y
    let A := revA M j p.z (1 + p.c) Y
    coeff j (smoothFactor p.b (testRate three solo p) * gain M Y) =
      (∑ r ∈ Finset.range M, A (r + 1)) - A 0 +
      alpha three solo p * W 1 +
      gainLoad three solo p * (∑ r ∈ Finset.range (j - 1), p.b ^ r * W (r + 2)) := by
  dsimp only
  rw [coeffPoleChange _ _ _ (1 + p.c) _ (by omega), reverseLead _ _ hM hj hz]
  rfl

/-- Inequality (7.10) on actual coefficients. The coefficient of W1 is left exact. -/
theorem lowerBound_actual {M g : ℕ} {solo : Bool} {p : GainParameters} {Y : Word}
    (hDom : Domain (M == 3) p) (hM : 3 ≤ M) (hg : 1 ≤ g) (hY : 0 < Y.sum)
    (hBound : Bounded M Y) (hRate : pathRate p.b < 1 + p.c)
    (hSingle : solo = true → pathCoeff M p.b (some Y) (M + g) ≤ 0) :
    let j := M + g
    let A := revA M j p.z (1 + p.c) Y
    let w := back j (source M p.z Y) (M + 1)
    lowerBound (M == 3) solo p M g A w ≤
      coeff j (smoothFactor p.b (testRate (M == 3) solo p) * gain M Y) := by
  dsimp only
  let j := M + g
  let l := 1 + p.c
  let A := revA M j p.z l Y
  let u := back j (source M p.z Y)
  let W := revW M j p.z Y
  let X := coeff j (smoothFactor p.b (testRate (M == 3) solo p) * gain M Y)
  let L := (∑ r ∈ Finset.range M, A (r + 1)) - A 0
  let a := alpha (M == 3) solo p
  let v := gainLoad (M == 3) solo p
  have hz : p.z ∈ Set.Icc (0 : ℝ) 1 := ⟨hDom.z_nonneg, hDom.z_le_one⟩
  have hv : 0 ≤ v := mul_nonneg (sub_nonneg.mpr hDom.b_le_z)
    (sub_nonneg.mpr (testRate_ge (M == 3) solo hDom hRate))
  have htr := truncate (j := j) (k := 2) hDom.b_nonneg hDom.z_nonneg
    (gain_nonnegative hBound) (by dsimp [j]; omega)
  change (∑ r ∈ Finset.range 2, p.b ^ r * W (r + 2)) ≤
    ∑ r ∈ Finset.range (j - 1), p.b ^ r * W (r + 2) at htr
  norm_num [Finset.sum_range_succ] at htr
  have hrev : X = L + a * W 1 + v *
      (∑ r ∈ Finset.range (j - 1), p.b ^ r * W (r + 2)) :=
    gain_reverse _ _ _ _ (by omega) (by dsimp [j]; omega) hz
  have hslot : L + a * W 1 + v * (W 2 + p.b * W 3) ≤ X := by
    rw [hrev]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htr hv)
  obtain ⟨h1, h2, h3⟩ := first_windows hM hg hz hY
  change W 1 = shortWin u 1 (M + 1) at h1
  change shortWin u 2 (M + 1) + payTwo p M g * u (M + 1) ≤ W 2 at h2
  change shortWin u 3 (M + 1) + payThree p M g * u (M + 1) ≤ W 3 at h3
  have hS : theta solo *
      (A 0 + beta p * u 1 + sigma p * (u 2 + p.b * u 3 + p.b ^ 2 * u 4)) ≤ 0 := by
    cases solo with
    | false => simp [theta]
    | true =>
        have hs := single_extra (p := p) (Y := Y) (by omega : 2 ≤ M)
          (by dsimp [j]; omega : 4 ≤ j) hDom.b_nonneg hDom.b_le_z hDom.z_le_one
          (hSingle rfl)
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num [theta]) hs
  change lowerBound (M == 3) solo p M g A (u (M + 1)) ≤ X
  rw [collect_lowerBound _ _ _ hM g u A (fun _ => rfl)]
  have hw := mul_le_mul_of_nonneg_left
    (add_le_add h2 (mul_le_mul_of_nonneg_left h3 hDom.b_nonneg)) hv
  change L + a * shortWin u 1 (M + 1) + v * _ + _ ≤ X
  rw [← h1]
  linarith only [hslot, hw, hS]

/-- Section 7's paired and single gain signs under the witness alternatives. -/
theorem actual_gain_nonneg {M g : ℕ} {solo : Bool} {p : GainParameters} {Y : Word}
    (hDom : Domain (M == 3) p) (hM : 3 ≤ M) (hg : 2 ≤ g ∨ (g = 1 ∧ 6 ≤ M))
    (hY : 0 < Y.sum) (hBound : Bounded M Y) (hRate : pathRate p.b < 1 + p.c)
    (hWitness : Witness solo M (revA M (M + g) p.z (1 + p.c) Y)
      (revB (M + g) (1 + p.c) Y))
    (hSingle : solo = true → pathCoeff M p.b (some Y) (M + g) ≤ 0) :
    0 ≤ coeff (M + g) (smoothFactor p.b (testRate (M == 3) solo p) * gain M Y) := by
  have hg1 : 1 ≤ g := by rcases hg with h | h <;> omega
  have hz : p.z ∈ Set.Icc (0 : ℝ) 1 := ⟨hDom.z_nonneg, hDom.z_le_one⟩
  have hM2 : 2 ≤ M := by omega
  let A := revA M (M + g) p.z (1 + p.c) Y
  let B := revB (M + g) (1 + p.c) Y
  let w := back (M + g) (source M p.z Y) (M + 1)
  have hrel (i) (hi : i < M) : B i = A i - p.z * A (i + 1) :=
    revB_eq p.z (1 + p.c) Y (by omega)
  by_cases hcut : 1 + p.c - testRate (M == 3) solo p ≤ p.z - p.b
  · have hw : 0 ≤ w := back_nonneg (source_nonnegative hM2 hz)
    have hone (he : g = 1) : A M = w * rankOne p M := by
      subst g
      exact rankOne_actual hM2 hz hY
    have hnon := lowerBound_nonneg hDom hcut hM hw hg hWitness hrel hone
    exact hnon.trans (lowerBound_actual hDom hM hg1 hY hBound hRate hSingle)
  · let W := revW M (M + g) p.z Y
    have hW (i) : 0 ≤ W i :=
      back_nonneg (nonnegative_mul (nonnegative_geom hz.1) (gain_nonnegative hBound))
    have hL : 0 ≤ (∑ r ∈ Finset.range M, A (r + 1)) - A 0 :=
      preliminary_nonneg hz.1 hz.2 (by omega) hWitness hrel
    have ha : 0 ≤ alpha (M == 3) solo p := sub_nonneg.mpr (le_of_not_ge hcut)
    have hv : 0 ≤ gainLoad (M == 3) solo p :=
      mul_nonneg (sub_nonneg.mpr hDom.b_le_z)
        (sub_nonneg.mpr (testRate_ge (M == 3) solo hDom hRate))
    rw [gain_reverse _ _ _ _ hM2 (by omega) hz]
    exact add_nonneg (add_nonneg hL (mul_nonneg ha (hW 1)))
      (mul_nonneg hv (Finset.sum_nonneg fun r _ =>
        mul_nonneg (pow_nonneg hDom.b_nonneg r) (hW (r + 2))))

end

end VatterExpansion

#print axioms VatterExpansion.single_extra
#print axioms VatterExpansion.gain_reverse
#print axioms VatterExpansion.lowerBound_actual
#print axioms VatterExpansion.actual_gain_nonneg

