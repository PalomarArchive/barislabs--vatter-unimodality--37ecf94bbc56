module

public import HighCoefficients
public import WitnessBounds

/-! The ternary affine estimate and the larger-ceiling consecutive gain bound. -/

@[expose] public section


namespace VatterHigh

open PowerSeries Vatter

noncomputable section

private theorem pow_bound {M : ℕ} {q a : ℝ} (ha : 0 < a) (haq : a ≤ q)
    (hcal : (2 - q) * q ^ M ≤ 1) : 2 - q ≤ 1 / a ^ M := by
  have hq := ha.trans_le haq
  refine ((le_div_iff₀ (pow_pos hq M)).mpr hcal).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ha M)
    (pow_le_pow_left₀ ha.le haq M)

private theorem cast_div_pow_bound {a : ℝ} (ha : (3 / 2 : ℝ) ≤ a)
    {m M : ℕ} (hm : 3 ≤ m) (hM : m ≤ M) : (M : ℝ) / a ^ M ≤ m / a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  have ha' : 0 < a := by linarith
  clear hM
  induction k with
  | zero => simp
  | succ k ih =>
      apply le_trans _ ih
      rw [Nat.add_succ, Nat.cast_succ, pow_succ]
      apply (div_le_div_iff₀ (mul_pos (pow_pos ha' _) ha') (pow_pos ha' _)).mpr
      have hm' : (3 : ℝ) ≤ (m+k : ℕ) := by exact_mod_cast (show 3 ≤ m+k by omega)
      have hstep : (↑(m + k) : ℝ) + 1 ≤ ↑(m + k) * a := by
        nlinarith only [hm', mul_nonneg (show 0 ≤ (↑(m+k) : ℝ) by positivity)
          (show 0 ≤ a - 3/2 by linarith)]
      calc
        _ ≤ ((↑(m+k) : ℝ) * a) * a ^ (m+k) :=
          mul_le_mul_of_nonneg_right hstep (pow_nonneg ha'.le _)
        _ = _ := by ring

private theorem larger_pow_bound {M : ℕ} (hM : 4 ≤ M) {q : ℝ}
    (hqa : (77 / 40 : ℝ) ≤ q) (hq : q < 2) (hcal : (2 - q) * q ^ M ≤ 1) :
    (2 - q) * (2 : ℝ) ^ (M - 1) ≤ 8 / (77 / 40 : ℝ) ^ 4 := by
  let a : ℝ := 77 / 40
  have hq₀ : 0 < q := by linarith
  have hq' : 2 - q ≤ 1 / a ^ M := pow_bound (by norm_num [a]) hqa hcal
  by_cases h4 : M = 4
  · subst M
    change (2 - q) * (2 : ℝ) ^ 3 ≤ 8 / a ^ 4
    calc
      (2 - q) * (2 : ℝ) ^ 3 ≤ 1 / a ^ 4 * (2 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hq' (by norm_num)
      _ = _ := by norm_num [a]
  · have hm : 5 ≤ M := by omega
    have hratio := cast_div_pow_bound (a := a) (by norm_num [a]) (m := 5) (by omega) hm
    let L : ℝ := 1 - 5 / (2 * a ^ 5)
    have hL : 0 < L := by norm_num [L, a]
    have hBern := one_add_mul_sub_le_pow (a := q / 2) (by linarith : -1 ≤ q/2) M
    have hrel := mul_le_mul_of_nonneg_left hq' (show 0 ≤ (M : ℝ) by positivity)
    have hLq : L ≤ (q / 2) ^ M := by
      unfold L
      rw [show (5 : ℝ) / (2 * a^5) = (5 / a^5) / 2 by ring]
      rw [show (M : ℝ) * (1 / a ^ M) = (M : ℝ) / a ^ M by ring] at hrel
      linarith only [hBern, hrel, hratio]
    have hcal' : 2 - q ≤ 1 / q ^ M := (le_div_iff₀ (pow_pos hq₀ M)).mpr hcal
    have hp : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    calc
      (2 - q) * (2 : ℝ) ^ (M - 1) ≤ 1 / q ^ M * (2 : ℝ) ^ (M - 1) :=
        mul_le_mul_of_nonneg_right hcal' (by positivity)
      _ = 1 / (2 * (q / 2) ^ M) := by
        rw [div_pow, hp]
        field_simp [(pow_pos hq₀ M).ne']
      _ ≤ 1 / (2 * L) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hLq (by norm_num))
      _ ≤ _ := by norm_num [L, a]

private def largeR : ℝ := (943 / 500) - 1 / rateDen 4 (943 / 500) (77 / 40)

private def largeD : ℝ := 8 / (77 / 40 : ℝ) ^ 4

private theorem larger_affine {M : ℕ} {Y : Word} (hM : 4 ≤ M) (hY : Bounded M Y)
    (k : ℕ) (hs : (943 / 500 : ℝ) ≤ realRatio Y (k + M)) :
    largeR * gainRank M Y (k + M + 1) - largeD ≤ gainRank M Y (k + M + 2) := by
  let s := realRatio Y (k + M)
  let a : ℝ := 77 / 40
  let s₀ : ℝ := 943 / 500
  have hK := rateDen_lower (s₀ := s₀) (a := a) (m := 4) (by omega) hM
    (by norm_num [s₀]) hs (by norm_num [a])
  have hp : 0 < rateDen 4 s₀ a := by norm_num [rateDen, s₀, a]
  have hcal : 1 < (2 - a) * a ^ M := by
    have hbase : 1 < (2 - a) * a ^ 4 := by norm_num [a]
    exact hbase.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num [a]) hM) (by norm_num [a]))
  have hA := gain_affine hY k (a := a) (d := largeD) (by norm_num [a]) hcal
    (by norm_num [largeD]) (fun q hq hq₂ hc => larger_pow_bound hM hq hq₂ hc)
    (by linarith) (hp.trans_le hK)
  have hR : largeR ≤ s - 1 / rateDen M s a :=
    sub_le_sub hs (div_le_div_of_nonneg_left (by norm_num) hp hK)
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hR (gainRank_nonneg hY _)) _).trans hA

/-- The exact ternary affine constants in Section 8.1. -/
theorem ternary_affine {Y : Word} (hY : Bounded 3 Y)
    (k : ℕ) (hs : (89 / 50 : ℝ) ≤ realRatio Y (k + 3)) :
    (3061 / 2000 : ℝ) * gainRank 3 Y (k + 4) - 161 / 250 ≤ gainRank 3 Y (k + 5) := by
  let s := realRatio Y (k + 3)
  let a : ℝ := 1839 / 1000
  let s₀ : ℝ := 89 / 50
  have hK := rateDen_lower (s₀ := s₀) (a := a) (m := 3) (by omega) le_rfl
    (by norm_num [s₀]) hs (by norm_num [a])
  have hp : 0 < rateDen 3 s₀ a := by norm_num [rateDen, s₀, a]
  have hc : 1 < (2 - a) * a ^ 3 := by norm_num [a]
  have hbase (q : ℝ) (haq : a ≤ q) (_ : q < 2) (hcal : (2 - q) * q ^ 3 ≤ 1) :
      (2 - q) * 2 ^ (3 - 1 : ℕ) ≤ (161 / 250 : ℝ) := by
    exact (mul_le_mul_of_nonneg_right (pow_bound (by norm_num [a]) haq hcal)
      (by norm_num : (0 : ℝ) ≤ 2 ^ (3-1 : ℕ))).trans (by norm_num [a])
  have hA := gain_affine hY k (a := a) (d := 161 / 250) (by norm_num [a]) hc
    (by norm_num) hbase (by linarith) (hp.trans_le hK)
  have hR : (3061 / 2000 : ℝ) ≤ s - 1 / rateDen 3 s a := by
    have hr : (3061 / 2000 : ℝ) ≤ s₀ - 1 / rateDen 3 s₀ a := by
      norm_num [rateDen, s₀, a]
    exact hr.trans (sub_le_sub hs (div_le_div_of_nonneg_left (by norm_num) hp hK))
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hR (gainRank_nonneg hY _)) _).trans hA

private theorem short_gain {M : ℕ} {Y : Word} (hM : 4 ≤ M)
    (k : ℕ) (hs₀ : (73 / 40 : ℝ) ≤ realRatio Y (k + M))
    (hs₁ : realRatio Y (k + M) ≤ 943 / 500) :
    (5 / 3 : ℝ) * gainRank M Y (k + M + 1) ≤ gainRank M Y (k + M + 2) := by
  let s := realRatio Y (k + M)
  let t := realRatio Y k
  let B := gainRank M Y (k + M + 1)
  have hs : 0 ≤ s := by linarith
  have hfac : 0 ≤ (s - 5 / 3) * (2 - s) :=
    mul_nonneg (by linarith) (by linarith)
  have hpow : (1 / 6 : ℝ) ≤ (s - 5 / 3) * (2 - s) * s ^ (M - 1) :=
    (short_interval hs₀ hs₁).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by omega)) hfac)
  have hcum : s ^ (M - 1) * realCum Y (k + 1) ≤ realCum Y (k + M) := by
    simpa only [show k+1+(M-1) = k+M by omega] using
      cumulative_mul_pow Y (k+1) (M-1) hs
        (show s ≤ realRatio Y (k+1+(M-1)) by
          rw [show k+1+(M-1) = k+M by omega])
  have hc := mul_le_mul_of_nonneg_left hcum hfac
  have hp := mul_le_mul_of_nonneg_right hpow (realCum_nonneg Y (k+1))
  have ht : t ≤ 2 := realRatio_le_two Y k
  have htc : realCum Y (k+1) ≤ 2 * realCum Y k := by
    rw [← realRatio_mul]
    exact mul_le_mul_of_nonneg_right ht (realCum_nonneg Y k)
  have hraw := rawGain M Y k
  have hB : B = (2 - s) * realCum Y (k+M) - realCum Y k := by
    unfold B
    rw [gainRank_succ, ite_eq_left (by omega : M ≤ k+M), show k+M-M=k by omega]
  change s * B + s * realCum Y k - realCum Y (k+1) ≤ _ at hraw
  change (5 / 3 : ℝ) * B ≤ _
  rw [hB] at hraw ⊢
  linarith only [hc, hp, hraw, htc]

/-- Any failure would give 3P + 1 ≤ 5B, forcing B < 3 and hence P ≥ 2B. -/
private theorem larger_round {B P : ℤ} (hB : 0 ≤ B)
    (h : largeR * (B : ℝ) - largeD ≤ P) : (5 / 3 : ℝ) * (B : ℝ) ≤ P := by
  by_contra! hbad
  have hgap : 3 * P < 5 * B := by
    exact_mod_cast (show (3 : ℝ) * P < 5 * B by linarith only [hbad])
  have hgap' : (3 : ℝ) * P + 1 ≤ 5 * B := by
    exact_mod_cast (show 3 * P + 1 ≤ 5 * B by omega)
  norm_num [largeR, largeD, rateDen] at h
  have hsmall : B < 3 := by exact_mod_cast (show (B : ℝ) < 3 by linarith only [h, hgap'])
  have h2 : (B : ℝ) ≤ 2 := by exact_mod_cast (show B ≤ 2 by omega)
  have hP : 2 * B - 1 < P := by
    exact_mod_cast (show (2 : ℝ) * B - 1 < P by linarith only [h, h2])
  omega

/-- The uniform 5/3 gain bound at all ceilings at least four. -/
theorem larger_gain {M : ℕ} {Y : Word} (hM : 4 ≤ M) (hY : Bounded M Y)
    (k : ℕ) (hs : (73 / 40 : ℝ) ≤ realRatio Y (k + M)) :
    (5 / 3 : ℝ) * gainRank M Y (k + M + 1) ≤ gainRank M Y (k + M + 2) := by
  by_cases hp : realRatio Y (k + M) ≤ 943 / 500
  · exact short_gain hM k hs hp
  · have h := larger_affine hM hY k (le_of_not_ge hp)
    obtain ⟨B, hB⟩ := gainRank_integral hY (k+M+1)
    obtain ⟨P, hP⟩ := gainRank_integral hY (k+M+2)
    rw [hB, hP] at h ⊢
    have hb := gainRank_nonneg hY (k+M+1)
    rw [hB] at hb
    exact larger_round (by exact_mod_cast hb) h

/-- The higher cumulative ratio bound required by the large-witness estimate. -/
theorem cumulative_above_witness {M j i : ℕ} {Y : Word} (hj : M < j) (hi : i ≤ j) :
    witnessRate M Y j ≤ realRatio Y (i - 2) :=
  (witnessRate_le_cumulativeRatio hj (by omega) Y).trans
    (realRatio_anti Y (by omega))

theorem larger_gain_at_witness {M j i : ℕ} {Y : Word} (hM : 4 ≤ M) (hY : Bounded M Y)
    (hi : M + 2 ≤ i) (hij : i ≤ j) (hlarge : (73 / 40 : ℝ) ≤ witnessRate M Y j) :
    (5 / 3 : ℝ) * gainRank M Y (i - 1) ≤ gainRank M Y i := by
  let k := i - (M + 2)
  have hs := hlarge.trans (cumulative_above_witness (by omega : M < j) hij)
  rw [show i - 2 = k + M by dsimp [k]; omega] at hs
  simpa only [show k+M+1=i-1 by dsimp [k]; omega, show k+M+2=i by dsimp [k]; omega] using
    larger_gain hM hY k hs

theorem ternary_affine_at_witness {j i : ℕ} {Y : Word} (hY : Bounded 3 Y)
    (hi : 5 ≤ i) (hij : i ≤ j) (hlarge : (89 / 50 : ℝ) ≤ witnessRate 3 Y j) :
    (3061 / 2000 : ℝ) * gainRank 3 Y (i - 1) - 161 / 250 ≤ gainRank 3 Y i := by
  let k := i - 5
  have hs := hlarge.trans (cumulative_above_witness (by omega : 3 < j) hij)
  rw [show i - 2 = k + 3 by dsimp [k]; omega] at hs
  simpa only [show k+4=i-1 by dsimp [k]; omega, show k+5=i by dsimp [k]; omega] using
    ternary_affine hY k hs

end

end VatterHigh

#print axioms VatterHigh.ternary_affine

#print axioms VatterHigh.larger_gain_at_witness
#print axioms VatterHigh.ternary_affine_at_witness

