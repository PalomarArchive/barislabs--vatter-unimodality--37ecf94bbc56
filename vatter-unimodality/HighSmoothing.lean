module

public import HighGrowth
public import AppliedGain
public import FixedChecks

/-! Smoothed gains above the large-witness cutoff, at ceilings at least four. -/

@[expose] public section


namespace VatterHigh

open PowerSeries Vatter VatterSigns

noncomputable section

/-- The paired rate for ceilings of at least four. -/
def pairedHighRate (b l : ℝ) : ℝ := (pathRate b + l) / 2

def upperHighRate (b : ℝ) : ℝ := 3 / 2 + path b / 2

/-- One-pole convolution of the actual gain. -/
def geomGain (M : ℕ) (b : ℝ) (Y : Word) (i : ℕ) : ℝ :=
  coeff i (geomSeries b * gain M Y)

theorem geomGain_nonneg {M : ℕ} {b : ℝ} {Y : Word}
    (hb : 0 ≤ b) (hY : Bounded M Y) (i : ℕ) : 0 ≤ geomGain M b Y i :=
  geom_gain_coeff_nonneg hb hY i

@[simp] theorem geomGain_zero (M : ℕ) (b : ℝ) (Y : Word) : geomGain M b Y 0 = 0 := by
  simp [geomGain, coeff_mul_range]

theorem geomGain_succ (M : ℕ) (b : ℝ) (Y : Word) (i : ℕ) :
    geomGain M b Y (i + 1) = gainRank M Y (i + 1) + b * geomGain M b Y i := by
  have he : tiltFactor b * (geomSeries b * gain M Y) = gain M Y := by
    rw [← mul_assoc, tilt_geomSeries, one_mul]
  have hc := congrArg (coeff (R := ℝ) (i + 1)) he
  rw [coeff_tilt_succ] at hc
  unfold geomGain
  linarith only [hc]

theorem appliedGain_sub (M : ℕ) (b R : ℝ) (Y : Word) {j : ℕ} (hj : 1 ≤ j) :
    appliedGainCoeff M b R Y j = gainRank M Y j - (R - b) * geomGain M b Y (j - 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [appliedGainCoeff_succ]
  change geomGain M b Y (i + 1) - R * geomGain M b Y i = _
  rw [geomGain_succ, Nat.succ_sub_one]
  ring

private theorem geomGain_sum (M : ℕ) (b : ℝ) (Y : Word) (i : ℕ) :
    geomGain M b Y i = ∑ r ∈ Finset.range (i + 1), b ^ (i - r) * gainRank M Y r := by
  unfold geomGain
  rw [mul_comm, coeff_mul_range]
  simp only [coeff_geomSeries, mul_comm, gainRank]

theorem upper_rate {b l : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hl₀ : 1 ≤ l) (hl₁ : l ≤ 2) :
    0 ≤ pairedHighRate b l - b ∧ pairedHighRate b l ≤ upperHighRate b := by
  have hb₀ := hb.1
  have hp : 0 ≤ path b := by unfold path; positivity
  unfold pairedHighRate upperHighRate pathRate
  constructor <;> linarith [hb.2]

private theorem geomGain_last_two {M j : ℕ} {b : ℝ} {Y : Word}
    (hY : Bounded M Y) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hj : 2 ≤ j) :
    geomGain M b Y (j - 1) ≤
      b ^ 2 * (∑ r ∈ Finset.range j, gainRank M Y r) +
      (1 - b ^ 2) * gainRank M Y (j - 1) + (b - b ^ 2) * gainRank M Y (j - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, geomGain_sum]
  rw [show k + 2 = (k + 1) + 1 by omega]
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel_left]
  have hhead :
      ∑ r ∈ Finset.range k, b ^ (k + 1 - r) * gainRank M Y r ≤
        b ^ 2 * ∑ r ∈ Finset.range k, gainRank M Y r := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hrk := Finset.mem_range.mp hr
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb.1 hb.2 (by omega))
      (gainRank_nonneg hY r)
  rw [pow_one]
  linarith only [hhead]

/-- The smoothed conclusion of (8.3) when the past two gain steps are large. -/
theorem high_smooth_two {M j : ℕ} {b l : ℝ} {Y : Word}
    (hY : Bounded M Y) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hj : 2 ≤ j)
    (hl₀ : 1 ≤ l) (hl₁ : l ≤ 2)
    (hAux : (33 / 40 : ℝ) * (∑ r ∈ Finset.range j, gainRank M Y r) ≤ gainRank M Y j)
    (hNow : (5 / 3 : ℝ) * gainRank M Y (j - 1) ≤ gainRank M Y j)
    (hPrev : (5 / 3 : ℝ) * gainRank M Y (j - 2) ≤ gainRank M Y (j - 1)) :
    0 ≤ appliedGainCoeff M b (pairedHighRate b l) Y j := by
  let p := (40 / 33 : ℝ) * b ^ 2 + (3 / 5) * (1 - b ^ 2) + (9 / 25) * (b - b ^ 2)
  have hbb : b ^ 2 ≤ b := sq_le hb.1 hb.2
  have h1 : 0 ≤ 1 - b ^ 2 := by linarith [hb.2]
  have h2 : 0 ≤ b - b ^ 2 := sub_nonneg.mpr hbb
  have hmain : geomGain M b Y (j - 1) ≤ p * gainRank M Y j := by
    have hT := geomGain_last_two hY hb hj
    have hF := mul_le_mul_of_nonneg_left hAux (sq_nonneg b)
    have hS := mul_le_mul_of_nonneg_left hNow h1
    have hN := mul_le_mul_of_nonneg_left hNow h2
    have hP := mul_le_mul_of_nonneg_left hPrev h2
    dsimp [p]
    linarith only [hT, hF, hS, hN, hP]
  obtain ⟨hR₀, hR⟩ := upper_rate hb hl₀ hl₁
  have hQ := geomGain_nonneg hb.1 hY (j - 1)
  have hRbar : 0 ≤ upperHighRate b - b := by linarith
  have hFixed : (upperHighRate b - b) * p ≤ 1 := sub_nonneg.mp (upper_smoothed b hb.1 hb.2)
  rw [appliedGain_sub M b _ Y (by omega)]
  apply sub_nonneg.mpr
  calc
    _ ≤ (upperHighRate b - b) * (p * gainRank M Y j) :=
      mul_le_mul (sub_le_sub_right hR _) hmain hQ hRbar
    _ ≤ gainRank M Y j := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (gainRank_nonneg hY _) hFixed

/-- The last two large-gain steps apply at every degree at least M+3. -/
theorem high_smooth_late {M j : ℕ} {b : ℝ} {Y : Word}
    (hM : 4 ≤ M) (hY : Bounded M Y) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hj : M + 3 ≤ j)
    (hLarge : (73 / 40 : ℝ) ≤ witnessRate M Y j)
    (hAux : (33 / 40 : ℝ) * (∑ r ∈ Finset.range j, gainRank M Y r) ≤ gainRank M Y j) :
    0 ≤ appliedGainCoeff M b (pairedHighRate b (witnessRate M Y j)) Y j := by
  have hl₁ := (witnessRate_chain (by omega : M < j) le_rfl Y).2.1.trans
    (realRatio_le_two Y (j-1))
  have h := larger_gain_at_witness hM hY (by omega : M+2≤j) le_rfl hLarge
  have hp := larger_gain_at_witness hM hY (by omega : M+2≤j-1) (by omega) hLarge
  rw [show j-1-1=j-2 by omega] at hp
  exact high_smooth_two hY hb (by omega) (by linarith) hl₁ hAux h hp

end

end VatterHigh

#print axioms VatterHigh.appliedGain_sub
#print axioms VatterHigh.high_smooth_two
#print axioms VatterHigh.high_smooth_late

