module

public import TernaryFirst
public import TernaryRate

/-! The ternary large-witness paired sign of Section 8.2. -/

@[expose] public section


namespace VatterTernary

open PowerSeries Vatter VatterHigh

noncomputable section

/-- For B ≥ 4 an integer failure forces B = 4, which also contradicts the affine bound. -/
private theorem round_ternary {B P : ℤ} (hB : 4 ≤ B)
    (h : (3061 / 2000 : ℝ) * (B : ℝ) - 161 / 250 ≤ P) :
    (3 / 2 : ℝ) * (B : ℝ) ≤ P := by
  by_contra! hbad
  have hgap : 2 * P < 3 * B := by
    exact_mod_cast (show (2 : ℝ) * P < 3 * B by linarith only [hbad])
  have ha : 3061 * B - 1288 ≤ 2000 * P := by
    exact_mod_cast (show (3061 : ℝ) * B - 1288 ≤ 2000 * P by linarith only [h])
  have h4 : B = 4 := by omega
  subst B
  omega

private theorem affine_round_at {i j : ℕ} {Y : Word} (hY : Bounded 3 Y)
    (hi : 5 ≤ i) (hij : i ≤ j) (hLarge : (89 / 50 : ℝ) ≤ witnessRate 3 Y j)
    (h3 : 3 < gainRank 3 Y (i-1)) :
    (3 / 2 : ℝ) * gainRank 3 Y (i-1) ≤ gainRank 3 Y i := by
  have h := ternary_affine_at_witness hY hi hij hLarge
  obtain ⟨B, hB⟩ := gainRank_integral hY (i-1)
  obtain ⟨P, hP⟩ := gainRank_integral hY i
  rw [hB] at h3
  rw [hB, hP] at h ⊢
  have hB₄ : 4 ≤ B := by
    have hB₃ : 3 < B := by exact_mod_cast h3
    omega
  exact round_ternary hB₄ h

private theorem third_and_later {n i j : ℕ} {Y : Word} (hY : Bounded 3 Y)
    (hn : 6 ≤ n) (hStart : GainStart Y n)
    (hLarge : (89 / 50 : ℝ) ≤ witnessRate 3 Y j)
    (hi : n+2 ≤ i) (hij : i ≤ j) : 5 ≤ gainRank 3 Y i := by
  induction i, hi using Nat.le_induction with
  | base => exact hStart.third
  | succ i _ ih =>
      have hprev := ih (by omega)
      have ha := ternary_affine_at_witness hY (by omega) hij hLarge
      rw [Nat.succ_sub_one] at ha
      linarith only [hprev, ha]

/-- From the first nonzero coefficient on, the ternary gains grow by at least 3/2. -/
theorem ternary_consecutive {n i j : ℕ} {Y : Word} (hY : Bounded 3 Y)
    (hn : 6 ≤ n) (hStart : GainStart Y n)
    (hLarge : (89 / 50 : ℝ) ≤ witnessRate 3 Y j)
    (hi : 1 ≤ i) (hij : i ≤ j) :
    (3 / 2 : ℝ) * gainRank 3 Y (i-1) ≤ gainRank 3 Y i := by
  by_cases h : i ≤ n
  · rw [hStart.zero _ (by omega), mul_zero]
    exact gainRank_nonneg hY _
  by_cases he : i = n + 1
  · subst i
    rw [Nat.add_sub_cancel]
    linarith only [hStart.head, hStart.next]
  by_cases hsmall : gainRank 3 Y (i-1) ≤ 3
  · have hnext := third_and_later hY hn hStart hLarge (by omega) hij
    linarith only [hsmall, hnext]
  exact affine_round_at hY (by omega) hij hLarge (lt_of_not_ge hsmall)

private theorem smoothed_of_tilt {j : ℕ} {b R : ℝ} {Y : Word} (hb : 0 ≤ b)
    (h : ∀ i ≤ j, 0 ≤ coeff i (tiltFactor R * gain 3 Y)) :
    0 ≤ appliedGainCoeff 3 b R Y j := by
  rw [appliedGainCoeff, smoothFactor,
    show tiltFactor R * geomSeries b * gain 3 Y =
      geomSeries b * (tiltFactor R * gain 3 Y) by ring, coeff_mul_range]
  apply Finset.sum_nonneg
  intro i _
  rw [coeff_geomSeries]
  exact mul_nonneg (pow_nonneg hb _) (h _ (by omega))

/-- The large-witness ternary paired sign with the rank-two condition on each gap. -/
theorem ternary_paired_gain {gs : List Word} {j : ℕ} {b R : ℝ} {Y : Word}
    (hY : Bounded 3 Y) (hThree : 3 ∈ Y) (hjoin : joinGaps gs = Y)
    (hbin : ∀ H ∈ gs, IsBinary H) (h2 : ∀ H ∈ gs, profile (some H) 2 = 2)
    (hb : b ∈ Set.Icc (0 : ℝ) (2 / 3)) (hLarge : (89 / 50 : ℝ) ≤ witnessRate 3 Y j)
    (hR : R ≤ ternaryPairedRate b (witnessRate 3 Y j)) :
    0 ≤ appliedGainCoeff 3 b R Y j := by
  have hlen := two_le_length_of_three hbin (hjoin.symm ▸ hThree)
  let n := 3 * gs.length
  have hn : 6 ≤ n := by dsimp [n]; omega
  have hStart : GainStart Y n := hjoin ▸ joinGain_start hlen hbin h2
  apply smoothed_of_tilt hb.1
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
      rw [coeff_tilt_succ, sub_nonneg]
      change R * gainRank 3 Y i ≤ gainRank 3 Y (i+1)
      by_cases hj : 6 ≤ j
      · have hR' : R ≤ 3 / 2 := hR.trans (ternary_paired_lt_three_halves hY hj hb).le
        have hc := ternary_consecutive hY hn hStart hLarge (by omega : 1 ≤ i+1) hi
        exact (mul_le_mul_of_nonneg_right hR' (gainRank_nonneg hY i)).trans
          (by simpa only [Nat.add_sub_cancel] using hc)
      · rw [hStart.zero i (by omega), hStart.zero (i+1) (by omega), mul_zero]

/-- The actual paired test at any later witness. -/
theorem ternary_paired_gain_at_witness {gs : List Word} {j v : ℕ} {b : ℝ} {Y : Word}
    (hY : Bounded 3 Y) (hThree : 3 ∈ Y) (hjoin : joinGaps gs = Y)
    (hbin : ∀ H ∈ gs, IsBinary H) (h2 : ∀ H ∈ gs, profile (some H) 2 = 2)
    (hb : b ∈ Set.Icc (0 : ℝ) (2 / 3)) (hj : 3 < j) (hjv : j ≤ v)
    (hLarge : (89 / 50 : ℝ) ≤ witnessRate 3 Y j) :
    0 ≤ appliedGainCoeff 3 b (ternaryPairedRate b (witnessRate 3 Y v)) Y j := by
  apply ternary_paired_gain hY hThree hjoin hbin h2 hb hLarge
  have hw := witnessRate_antitone hj hjv Y
  unfold ternaryPairedRate
  linarith only [hw]

/-- An entry point using a condition on reordering any exposed end gap. -/
theorem ternary_paired_gain_of_exposed {j v : ℕ} {b : ℝ} {Y : Word}
    (hYp : PositiveHost Y) (hY : Bounded 3 Y) (hThree : 3 ∈ Y)
    (hb : b ∈ Set.Icc (0 : ℝ) (2 / 3)) (hj : 3 < j) (hjv : j ≤ v)
    (hLarge : (89 / 50 : ℝ) ≤ witnessRate 3 Y j)
    (hGap : ∀ H K : Word, IsBinary H → (K ++ 3 :: H).sum = Y.sum →
      hostSeries (K ++ 3 :: H) = hostSeries Y → profile (some H) 2 = 2) :
    0 ≤ appliedGainCoeff 3 b (ternaryPairedRate b (witnessRate 3 Y v)) Y j := by
  obtain ⟨gs, _, hbin, hjoin⟩ := exists_joinGaps hYp hY
  refine ternary_paired_gain_at_witness hY hThree hjoin hbin ?_ hb hj hjv hLarge
  intro H hH
  have hlen := two_le_length_of_three hbin (hjoin.symm ▸ hThree)
  obtain ⟨ks, _, _, hsum, hseries⟩ := expose_gap_at_end hH hlen hbin
  rw [hjoin] at hsum hseries
  exact hGap H (joinGaps ks) (hbin H hH) hsum.symm hseries.symm

end

end VatterTernary

#print axioms VatterTernary.ternary_consecutive
#print axioms VatterTernary.ternary_paired_gain_at_witness
#print axioms VatterTernary.ternary_paired_gain_of_exposed

