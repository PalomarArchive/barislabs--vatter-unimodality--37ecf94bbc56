module

public import GainPoleChange
public import Mathlib.Tactic.FieldSimp

/-! Positivity, pole truncation, and the two local window payments. -/

@[expose] public section


namespace VatterExpansion

open PowerSeries Vatter VatterSigns

noncomputable section

/-- Coefficientwise nonnegativity suffices for all discarded geometric terms. -/
def NonnegativeSeries (F : PowerSeries ℝ) : Prop := ∀ n, 0 ≤ coeff n F

theorem nonnegative_mul {F G : PowerSeries ℝ}
    (hF : NonnegativeSeries F) (hG : NonnegativeSeries G) :
    NonnegativeSeries (F * G) := by
  intro n
  rw [coeff_mul_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hF i) (hG (n - i))

theorem nonnegative_geom {b : ℝ} (hb : 0 ≤ b) : NonnegativeSeries (geomSeries b) := by
  intro n
  rw [coeff_geomSeries]
  exact pow_nonneg hb n

private theorem profile_one_le (Y : Word) : profile (some Y) 1 ≤ 1 := by
  by_cases h : 0 < Y.sum
  · rw [profile_one h]
  · rw [(profile_eq_zero_iff Y 1).mpr (by omega)]
    norm_num

/-- The cumulative ratio bounds every ordinary step from the second one. -/
theorem profile_doubling (Y : Word) (n : ℕ) :
    profile (some Y) (n + 1) ≤ 2 * profile (some Y) n := by
  cases n with
  | zero => rw [profile_zero, mul_one]; exact (profile_one_le Y).trans (by norm_num)
  | succ n =>
      have h : profile (some Y) (n + 2) ≤
          (ratio Y (n + 1) : ℝ) * profile (some Y) (n + 1) := by
        unfold profile
        exact_mod_cast rank_le_ratio_mul Y n
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (ratio_mem_Icc Y _).2)
        (profile_nonneg Y _))

theorem gain_nonnegative {M : ℕ} {Y : Word} (hY : Bounded M Y) : NonnegativeSeries (gain M Y) := by
  intro n
  rw [gain_eq_append M Y hY, map_sub, coeff_hostSeries, coeff_hostSeries, sub_nonneg]
  rw [profile_eq_card, profile_eq_card, Nat.cast_le]
  apply Finset.card_le_card
  intro A hA
  obtain ⟨hf, hn⟩ := mem_wordsOfWeight.mp hA
  exact mem_wordsOfWeight.mpr ⟨by simpa using fits_append hf (Fits.nil [M]), hn⟩

theorem correction_mono {M : ℕ} (hM : 2 ≤ M) {b z : ℝ}
    (hb : 0 ≤ b) (hbz : b ≤ z) (hz : z ≤ 1) :
    pathCorrection M b ≤ pathCorrection M z := by
  have hu : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, hbz.trans hz⟩
  have hv : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.trans hbz, hz⟩
  unfold pathCorrection
  apply (div_le_div_iff₀ (path_den_pos hM hu) (path_den_pos hM hv)).2
  have hsum : b ^ M * bracket z M ≤ z ^ M * bracket b M := by
    rw [bracket_eq_sum, bracket_eq_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have him : i ≤ M := (Finset.mem_range.mp hi).le
    rw [show b ^ M = b ^ i * b ^ (M - i) by rw [← pow_add]; congr 1; omega,
      show z ^ M = z ^ i * z ^ (M - i) by rw [← pow_add]; congr 1; omega]
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbz (M - i))
      (mul_nonneg (pow_nonneg hb i) (pow_nonneg hv.1 i))
    nlinarith only [hpow]
  linarith only [hsum]

theorem source_nonnegative {M : ℕ} {z : ℝ} {Y : Word}
    (hM : 2 ≤ M) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    NonnegativeSeries (source M z Y) := by
  unfold source
  apply nonnegative_mul (nonnegative_geom hz.1)
  intro n
  simp only [map_add, coeff_hostSeries, coeff_C]
  exact add_nonneg (profile_nonneg Y n)
    (by split_ifs; exacts [pathCorrection_nonneg hM hz, le_rfl])

theorem source_zero (M : ℕ) (z : ℝ) (Y : Word) :
    coeff 0 (source M z Y) = 1 + pathCorrection M z := by
  rw [source, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero, map_add,
    coeff_geomSeries, pow_zero, coeff_hostSeries, coeff_zero_C, profile_zero, one_mul]

theorem source_step (M : ℕ) (z : ℝ) (Y : Word) (n : ℕ) :
    coeff (n + 1) (source M z Y) =
      profile (some Y) (n + 1) + z * coeff n (source M z Y) := by
  have h : tiltFactor z * source M z Y = hostSeries Y + C (pathCorrection M z) := by
    rw [source, ← mul_assoc, tilt_geomSeries, one_mul]
  have hc := congrArg (coeff (R := ℝ) (n + 1)) h
  simp only [coeff_tilt_succ, map_add, coeff_hostSeries, coeff_succ_C, add_zero] at hc
  linarith

theorem source_growth {M : ℕ} {z : ℝ} {Y : Word}
    (hM : 2 ≤ M) (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    coeff (n + 1) (source M z Y) ≤ 2 * coeff n (source M z Y) := by
  induction n with
  | zero =>
      rw [source_step, source_zero]
      have hγ := pathCorrection_nonneg hM hz
      have hp := profile_one_le Y
      have h := mul_le_of_le_one_left (show 0 ≤ 1 + pathCorrection M z by linarith) hz.2
      linarith
  | succ n ih =>
      rw [source_step M z Y (n + 1)]
      have h := profile_doubling Y (n + 1)
      have hh := mul_le_mul_of_nonneg_left ih hz.1
      linarith only [h, hh, source_step M z Y n]

/-- Initial convolution terms are a lower bound when the input coefficients are nonnegative. -/
theorem truncate {F : PowerSeries ℝ} {b z : ℝ} {j k : ℕ}
    (hb : 0 ≤ b) (hz : 0 ≤ z) (hF : NonnegativeSeries F) (hk : k ≤ j - 1) :
    (∑ r ∈ Finset.range k, b ^ r * back j (geomSeries z * F) (r + 2)) ≤
      ∑ r ∈ Finset.range (j - 1), b ^ r * back j (geomSeries z * F) (r + 2) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
  intro r _ _
  exact mul_nonneg (pow_nonneg hb r) (back_nonneg (nonnegative_mul (nonnegative_geom hz) hF))

/-- The gap constants in the two columns of the manuscript's table. -/
def payTwo (p : GainParameters) (M g : ℕ) : ℝ :=
  if 3 ≤ g then 1 / 2 else if g = 2 then
    if M ≤ 4 then bracket p.z M / VatterGain.gapDenominator p M else 1 / 2
  else 0

def payThree (p : GainParameters) (M g : ℕ) : ℝ :=
  if 3 ≤ g then 3 / 4 else if g = 2 then
    if M ≤ 4 then (bracket p.z M + p.z ^ (M - 1)) / VatterGain.gapDenominator p M else 1 / 2
  else 0

theorem gainTail_pay (three solo : Bool) (p : GainParameters) (M g : ℕ) :
    VatterGain.gainTail three solo p M g =
      gainCoefficient three solo p (M + 1) - 1 +
        VatterGain.gainLoad three solo p * (payTwo p M g + p.b * payThree p M g) := by
  unfold VatterGain.gainTail payTwo payThree
  split_ifs <;> dsimp only <;> ring

private theorem window_two_exact {M : ℕ} {z : ℝ} {Y : Word}
    (hM : 2 ≤ M) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hY : 0 < Y.sum) :
    coeff 1 (source M z Y) =
      VatterGain.gapDenominator ⟨z, 0, 0⟩ M / (bracket z M - z ^ M) := by
  rw [source_step, profile_one hY, source_zero, pathCorrection, VatterGain.gapDenominator]
  dsimp only
  field_simp [(path_den_pos hM hz).ne']; ring

/-- The extra tails in W2 and W3 pay their two prescribed constants. -/
theorem window_payments {M g : ℕ} {p : GainParameters} {Y : Word}
    (hM : 3 ≤ M) (hg : 1 ≤ g) (hz : p.z ∈ Set.Icc (0 : ℝ) 1) (hY : 0 < Y.sum) :
    let j := M + g
    let u := back j (source M p.z Y)
    let w := u (M + 1)
    let G := back j (correctionSeries M p.z)
    payTwo p M g * w ≤ u (M + 2) + G 2 ∧
      payThree p M g * w ≤ u (M + 2) + u (M + 3) + G 3 := by
  dsimp only
  let j := M + g
  let u := back j (source M p.z Y)
  let G := back j (correctionSeries M p.z)
  let v := fun n => coeff n (source M p.z Y)
  have hM2 : 2 ≤ M := by omega
  have hG (i) : 0 ≤ G i := back_nonneg (coeff_correctionSeries_nonneg hM2 hz)
  have hu (i) : 0 ≤ u i := back_nonneg (source_nonnegative hM2 hz)
  have hu_at (i : ℕ) (hi : i ≤ g) : u (M + i) = v (g - i) := by
    unfold u v j
    rw [back_eq (by omega : M + i ≤ M + g), Nat.add_sub_add_left]
  have hw := hu_at 1 hg
  have hw2 := hu_at 2
  have hw3 := hu_at 3
  change payTwo p M g * u (M + 1) ≤ u (M + 2) + G 2 ∧
    payThree p M g * u (M + 1) ≤ u (M + 2) + u (M + 3) + G 3
  by_cases hg3 : 3 ≤ g
  · have h2 := source_growth (Y := Y) hM2 hz (g - 2)
    have h3 := source_growth (Y := Y) hM2 hz (g - 3)
    change v (g - 2 + 1) ≤ 2 * v (g - 2) at h2
    change v (g - 3 + 1) ≤ 2 * v (g - 3) at h3
    rw [show g - 2 + 1 = g - 1 by omega] at h2
    rw [show g - 3 + 1 = g - 2 by omega] at h3
    rw [hw, hw2 (by omega), hw3 hg3]
    simp only [payTwo, payThree, ite_eq_left hg3]
    constructor <;> linarith only [h2, h3, hG 2, hG 3]
  · by_cases hg2 : g = 2
    · by_cases hm : M ≤ 4
      · let D := bracket p.z M - p.z ^ M
        let dd := VatterGain.gapDenominator p M
        have hD : 0 < D := path_den_pos hM2 hz
        have hwv : u (M + 1) = dd / D := by
          rw [hw, hg2]
          change v 1 = dd / D
          exact window_two_exact hM2 hz hY
        have huv : u (M + 2) = bracket p.z M / D := by
          rw [hw2 (by omega), hg2]
          change coeff 0 (source M p.z Y) = bracket p.z M / D
          rw [source_zero, pathCorrection]
          change 1 + p.z ^ M / D = bracket p.z M / D
          field_simp [hD.ne']
          simp [D]
        have hu3 : u (M + 3) = 0 := ite_eq_right (by dsimp [j]; omega)
        have hG2 : G 2 = 0 := by
          unfold G
          rw [back_eq (show 2 ≤ j by dsimp [j]; omega)]
          exact coeff_correctionSeries_tail hM2 hz (by dsimp [j]; omega)
        have hG3 : G 3 = p.z ^ (M - 1) / D := by
          unfold G
          rw [back_eq (show 3 ≤ j by dsimp [j]; omega),
            show j - 3 = M - 1 by dsimp [j]; omega,
            coeff_correctionSeries hM2 hz, show M - (M - 1) = 1 by omega]
          simp [bracket, prefixSum, D]
        have hd : 0 < dd := add_pos_of_pos_of_nonneg hD (mul_nonneg hz.1
          (zero_le_one.trans (one_le_bracket hz.1 (by omega))))
        rw [hwv, huv, hu3, hG2, hG3]
        simp only [payTwo, payThree, ite_eq_right hg3, ite_eq_left hg2, ite_eq_left hm, add_zero]
        change bracket p.z M / dd * (dd / D) ≤ bracket p.z M / D ∧
          (bracket p.z M + p.z ^ (M - 1)) / dd * (dd / D) ≤
            bracket p.z M / D + p.z ^ (M - 1) / D
        constructor <;> field_simp [hd.ne', hD.ne'] <;> linarith
      · have hv := source_growth (Y := Y) hM2 hz 0
        rw [hw, hw2 (by omega), hg2]
        simp only [payTwo, payThree, ite_eq_right (show ¬3 ≤ (2 : ℕ) by decide), ite_true,
          show ¬(M ≤ 4) from hm]
        change (1 / 2 : ℝ) * v 1 ≤ v 0 + G 2 ∧
          (1 / 2 : ℝ) * v 1 ≤ v 0 + u (M + 3) + G 3
        constructor <;> linarith only [hv, hG 2, hG 3, hu (M + 3)]
    · simp only [payTwo, payThree, ite_eq_right hg3, ite_eq_right hg2, zero_mul]
      exact ⟨add_nonneg (hu _) (hG _), add_nonneg (add_nonneg (hu _) (hu _)) (hG _)⟩

/-- The gap-one rank identity \(A_M=w(z-c-z^M/[M]_z)\). -/
theorem rankOne_actual {M : ℕ} {p : GainParameters} {Y : Word}
    (hM : 2 ≤ M) (hz : p.z ∈ Set.Icc (0 : ℝ) 1) (hY : 0 < Y.sum) :
    revA M (M + 1) p.z (1 + p.c) Y M =
      back (M + 1) (source M p.z Y) (M + 1) * VatterGain.rankOne p M := by
  unfold revA VatterGain.rankOne
  rw [back_eq (show M ≤ M + 1 by omega), back_eq (le_rfl : M + 1 ≤ M + 1),
    show M + 1 - M = 1 by omega, Nat.sub_self, source_step, profile_one hY, source_zero]
  have hb : 0 < bracket p.z M := zero_lt_one.trans_le (one_le_bracket hz.1 (by omega))
  unfold pathCorrection
  field_simp [(path_den_pos hM hz).ne', hb.ne']; ring

end

end VatterExpansion

#print axioms VatterExpansion.profile_doubling
#print axioms VatterExpansion.gain_nonnegative
#print axioms VatterExpansion.correction_mono
#print axioms VatterExpansion.source_growth
#print axioms VatterExpansion.truncate
#print axioms VatterExpansion.gainTail_pay
#print axioms VatterExpansion.window_payments
#print axioms VatterExpansion.rankOne_actual
