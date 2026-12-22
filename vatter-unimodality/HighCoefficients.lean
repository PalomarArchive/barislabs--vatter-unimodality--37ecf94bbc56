module

public import GainTruncation
public import Centre
public import HighRational
public import Mathlib.Algebra.Ring.GeomSum

/-! Capped gains and cumulative counts in Section 8.1. -/

@[expose] public section


namespace VatterHigh

open PowerSeries Vatter VatterExpansion VatterSigns

noncomputable section

/-- The actual gain coefficient of a host at the fixed ceiling. -/
abbrev gainRank (M : ℕ) (Y : Word) (i : ℕ) : ℝ := coeff i (gain M Y)

theorem gainRank_nonneg {M : ℕ} {Y : Word} (hY : Bounded M Y) (i : ℕ) :
    0 ≤ gainRank M Y i := gain_nonnegative hY i

theorem gainRank_integral {M : ℕ} {Y : Word} (hY : Bounded M Y) (i : ℕ) :
    ∃ B : ℤ, gainRank M Y i = B := by
  refine ⟨((wordsOfWeight (Y ++ [M]) i).card : ℤ) - (wordsOfWeight Y i).card, ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  simp only [gainRank, gain_eq_append M Y hY, map_sub, coeff_hostSeries, profile_eq_card]

private theorem kernel_tail (M : ℕ) :
    kernel M = uncappedKernel - X ^ (M + 1) * geomSeries 1 := by
  ext n
  cases n with
  | zero =>
      rw [map_sub, coeff_X_pow_mul']
      simp [coeff_uncappedKernel, kernel]
  | succ n =>
      rw [coeff_kernel_succ, map_sub, coeff_uncappedKernel, coeff_X_pow_mul']
      simp only [Nat.succ_ne_zero, ite_false, coeff_geomSeries, one_pow]
      by_cases h : M ≤ n <;> simp [h, show (M + 1 ≤ n + 1) ↔ M ≤ n by omega]

private theorem geom_one_cumulative (Y : Word) (n : ℕ) :
    coeff n (geomSeries 1 * hostSeries Y) = realCum Y n := by
  rw [mul_comm, coeff_mul_range, ← sum_profile]
  simp only [coeff_geomSeries, one_pow, mul_one, coeff_hostSeries]

private def wholeGain (Y : Word) : PowerSeries ℝ := 1 + uncappedKernel * hostSeries Y

private theorem uncapped_succ (Y : Word) (n : ℕ) :
    coeff (n + 1) (wholeGain Y) = (2 - realRatio Y n) * realCum Y n := by
  rw [wholeGain, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero _), zero_add, mul_comm,
    coeff_mul_range, Finset.sum_range_succ, sub_mul, realRatio_mul]
  have h : (∑ i ∈ Finset.range (n + 1), coeff i (hostSeries Y) *
      coeff (n + 1 - i) uncappedKernel) = realCum Y n := by
    rw [← sum_profile]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    simp [ite_eq_right (by omega : n + 1 - i ≠ 0)]
  rw [h, coeff_hostSeries, Nat.sub_self, coeff_uncappedKernel, ite_eq_left rfl, realCum_succ]
  ring

/-- The capped gain agrees with the uncapped one through the ceiling. -/
theorem gainRank_succ (M : ℕ) (Y : Word) (n : ℕ) :
    gainRank M Y (n + 1) = (2 - realRatio Y n) * realCum Y n -
      if M ≤ n then realCum Y (n - M) else 0 := by
  have he : gain M Y = wholeGain Y - X ^ (M + 1) * (geomSeries 1 * hostSeries Y) := by
    rw [gain, kernel_tail, wholeGain]
    ring
  change coeff (n+1) (gain M Y) = _
  rw [he, map_sub, uncapped_succ, coeff_X_pow_mul']
  simp [show (M+1 ≤ n+1) ↔ M ≤ n by omega,
    show n+1-(M+1) = n-M by omega, geom_one_cumulative]

/-- Earlier cumulative ratios bound the product across a whole interval. -/
theorem cumulative_mul_pow (Y : Word) (k d : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (h : s ≤ realRatio Y (k + d)) : s ^ d * realCum Y k ≤ realCum Y (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have h' := h.trans (realRatio_anti Y (show k+d ≤ k+(d+1) by omega))
      calc
        s ^ (d + 1) * realCum Y k = s * (s ^ d * realCum Y k) := by rw [pow_succ]; ring
        _ ≤ s * realCum Y (k + d) := mul_le_mul_of_nonneg_left (ih h') hs
        _ ≤ realRatio Y (k + d) * realCum Y (k + d) :=
          mul_le_mul_of_nonneg_right h' (realCum_nonneg Y _)
        _ = realCum Y (k + (d + 1)) := realRatio_mul Y (k + d)

private theorem cumulative_le_pow (Y : Word) (n : ℕ) : realCum Y n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n h =>
      rw [← realRatio_mul, pow_succ']
      exact mul_le_mul (realRatio_le_two Y n) h (realCum_nonneg Y n) (by norm_num)

/-- The form of (8.1) with no subtractions in the rank indices. -/
theorem rawGain (M : ℕ) (Y : Word) (k : ℕ) :
    let s := realRatio Y (k + M)
    let B := gainRank M Y (k + M + 1)
    s * B + s * realCum Y k - realCum Y (k + 1) ≤ gainRank M Y (k + M + 2) := by
  dsimp only
  have he := realRatio_mul Y (k + M)
  have hf := realRatio_anti Y (show k + M ≤ k + M + 1 by omega)
  rw [show k + M + 2 = (k + M + 1) + 1 by omega, gainRank_succ, gainRank_succ,
    ite_eq_left (by omega : M ≤ k + M), ite_eq_left (by omega : M ≤ k + M + 1),
    show k + M - M = k by omega, show k + M + 1 - M = k + 1 by omega, ← he]
  have hg := mul_le_mul_of_nonneg_right (sub_le_sub_left hf 2) (realCum_nonneg Y (k+M+1))
  rw [← he] at hg
  linarith only [hg]

/-- Near the ceiling the recurrence has a one-unit correction. -/
theorem rawGain_first (M : ℕ) (Y : Word) (hM : 1 ≤ M) :
    realRatio Y (M - 1) * gainRank M Y M - 1 ≤ gainRank M Y (M + 1) := by
  have h := realRatio_anti Y (show M-1 ≤ M by omega)
  have he := realRatio_mul Y (M-1)
  rw [show M-1+1=M by omega] at he
  have hp := mul_le_mul_of_nonneg_right (sub_le_sub_left h 2) (realCum_nonneg Y M)
  have heG : gainRank M Y M = (2 - realRatio Y (M-1)) * realCum Y (M-1) := by
    simpa only [show M-1+1=M by omega, ite_eq_right (by omega : ¬M ≤ M-1), sub_zero] using
      gainRank_succ M Y (M-1)
  rw [heG, gainRank_succ]
  simp only [le_rfl, ite_eq_left, Nat.sub_self, realCum_zero]
  rw [← he] at hp ⊢
  linarith only [hp]

private theorem bracket_step (q : ℝ) (m : ℕ) : bracket q (m + 1) = 1 + q * bracket q m := by
  rw [bracket_eq_sum, Finset.sum_range_succ', bracket_eq_sum, Finset.mul_sum]
  simp [pow_succ', add_comm]

private theorem cumulative_iterate (Y : Word) (k m : ℕ) {q d : ℝ} (hq : 0 ≤ q)
    (h : ∀ i < m, realCum Y (k + i + 1) ≤ q * realCum Y (k + i) + d) :
    realCum Y (k + m) ≤ q ^ m * realCum Y k + d * bracket q m := by
  induction m with
  | zero => simp [bracket, prefixSum]
  | succ m ih =>
      have hi := ih (fun i hi => h i (by omega))
      calc
        realCum Y (k + (m + 1)) ≤ q * realCum Y (k + m) + d := h m (by omega)
        _ ≤ q * (q ^ m * realCum Y k + d * bracket q m) + d :=
          add_le_add (mul_le_mul_of_nonneg_left hi hq) le_rfl
        _ = _ := by rw [pow_succ, bracket_step]; ring

/-- Bounded cumulative excess using only positive-rank steps. -/
theorem cumulative_excess {M : ℕ} {Y : Word} (hY : Bounded M Y)
    {q d : ℝ} (hq : 1 < q) (hcal : (2 - q) * q ^ M ≤ 1) (hd : 0 ≤ d)
    (hbase : q < 2 → (2 - q) * (2 : ℝ) ^ (M - 1) ≤ d) (n : ℕ) :
    realCum Y (n + 1) - q * realCum Y n ≤ d := by
  by_cases hq₂ : q < 2
  · have hz : 0 ≤ 2 - q := by linarith
    have hgeo : (2 - q) * bracket q M ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_right (show 0 < q - 1 by linarith)).mp
      rw [mul_assoc, bracket_eq_sum, geom_sum_mul, one_mul]
      linarith only [hcal]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        by_cases hM : n < M
        · have hc := realRatio_le_two Y n
          have hn := realRatio_mul Y n
          have hs := mul_le_mul_of_nonneg_right (sub_le_sub_right hc q) (realCum_nonneg Y n)
          have hp : realCum Y n ≤ (2 : ℝ) ^ (M - 1) :=
            (cumulative_le_pow Y n).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          have hh := mul_le_mul_of_nonneg_left hp hz
          linarith only [hn, hs, hh, hbase hq₂]
        · let k := n - M
          have he : k + M = n := by dsimp [k]; omega
          have hc := cumulative_iterate Y k M (d := d) (by linarith : 0 ≤ q)
            (fun i hi => by
              have hh := ih (k + i) (by omega)
              linarith only [hh])
          rw [he] at hc
          have hP := gainRank_nonneg hY (n + 1)
          rw [gainRank_succ, ite_eq_left (by omega : M ≤ n)] at hP
          change 0 ≤ (2 - realRatio Y n) * realCum Y n - realCum Y k at hP
          have hprod := mul_le_mul_of_nonneg_left hc hz
          have hcal' := mul_le_mul_of_nonneg_right hcal (realCum_nonneg Y k)
          have hgeo' := mul_le_mul_of_nonneg_right hgeo hd
          have hr := realRatio_mul Y n
          linarith only [hP, hprod, hcal', hgeo', hr]
  · have hr := realRatio_mul Y n
    have hh := mul_le_mul_of_nonneg_right
      ((realRatio_le_two Y n).trans (le_of_not_gt hq₂)) (realCum_nonneg Y n)
    linarith only [hr, hh, hd]

/-- Rational comparison against the previous gain as in Section 8.1. -/
theorem gain_affine {M : ℕ} {Y : Word} (hY : Bounded M Y)
    (k : ℕ) {a d : ℝ} (ha : 0 < a) (haM : 1 < (2 - a) * a ^ M) (hd : 0 ≤ d)
    (hbase : ∀ q, a ≤ q → q < 2 → (2 - q) * q ^ M ≤ 1 →
      (2 - q) * (2 : ℝ) ^ (M - 1) ≤ d)
    (hs : 1 < realRatio Y (k + M)) (hK : 0 < rateDen M (realRatio Y (k + M)) a) :
    let s := realRatio Y (k + M)
    let B := gainRank M Y (k + M + 1)
    (s - 1 / rateDen M s a) * B - d ≤ gainRank M Y (k + M + 2) := by
  dsimp only
  let s := realRatio Y (k + M)
  let q := comparisonRate M s a
  let B := gainRank M Y (k + M + 1)
  obtain ⟨hsq, haq, hcal⟩ := comparisonRate_spec hs ha haM hK
  have hZ := cumulative_excess hY (hs.trans_le hsq) hcal hd (fun h => hbase q haq h hcal) k
  have hS := cumulative_mul_pow Y k M (by linarith : 0 ≤ s) le_rfl
  have hs₂ : s ≤ 2 := realRatio_le_two Y (k + M)
  have hB : rateExcess M s * realCum Y k ≤ B := by
    unfold B
    rw [gainRank_succ, ite_eq_left (by omega : M ≤ k+M), show k+M-M=k by omega]
    have hh := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hs₂)
    change _ ≤ (2 - s) * realCum Y (k+M) - realCum Y k
    unfold rateExcess
    linarith only [hh]
  have hcost := comparisonRate_cost hK (gainRank_nonneg hY _) hB
  have hraw := rawGain M Y k
  change s * B + s * realCum Y k - realCum Y (k+1) ≤ _ at hraw
  change (q - s) * realCum Y k ≤ B / rateDen M s a at hcost
  rw [show B / rateDen M s a = 1 / rateDen M s a * B by ring] at hcost
  change (s - 1 / rateDen M s a) * B - d ≤ _
  linarith only [hZ, hcost, hraw]

end

end VatterHigh

#print axioms VatterHigh.gainRank_integral
#print axioms VatterHigh.gainRank_succ
#print axioms VatterHigh.cumulative_mul_pow
#print axioms VatterHigh.rawGain
#print axioms VatterHigh.rawGain_first

#print axioms VatterHigh.cumulative_excess
#print axioms VatterHigh.gain_affine

