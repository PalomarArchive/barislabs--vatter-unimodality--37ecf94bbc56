module

public import BoundaryFront
public import BinaryArmWindows

/-! Actual host comparisons just past ceilings three to five. -/

@[expose] public section


namespace VatterBoundaryArm

open PowerSeries Set Vatter VatterSigns VatterHigh VatterBinaryArm

noncomputable section

private theorem top_le_one (M : ℕ) : (boundaryTop M : ℝ) ≤ 1 := by
  unfold boundaryTop
  split_ifs <;> norm_num

/-- The early gain order makes every preceding gain vanish when the ceiling gain is one. -/
theorem zero_gain_below_one {M v : ℕ} {Y : Word} (hM : 1 ≤ M) (hv : M < v)
    (hY : Bounded M Y) (hl : 1 < witnessRate M Y v) (hOne : gainRank M Y M = 1) :
    ∀ i < M, gainRank M Y i = 0 := by
  let l := witnessRate M Y v
  have hstep (i : ℕ) (hi : i < M) : l * gainRank M Y i ≤ gainRank M Y (i+1) := by
    have h := early_gain_at_witness hv (show i+1≤M by omega) hY
    rw [coeff_tilt_succ, sub_nonneg] at h
    exact h
  have upper (i : ℕ) (hi : i ≤ M-1) : gainRank M Y (i+1) ≤ 1 := by
    refine Nat.decreasingInduction (motive := fun n _ => gainRank M Y (n+1) ≤ 1) ?_ ?_ hi
    · intro k hk ih
      exact ((le_mul_of_one_le_left (gainRank_nonneg hY (k+1)) hl.le).trans
        (hstep (k+1) (by omega))).trans ih
    · rw [Nat.sub_add_cancel hM, hOne]
  intro i hi
  have hu := (hstep i hi).trans (upper i (by omega))
  have ht : gainRank M Y i < 1 := by
    by_contra! h
    exact hl.not_ge ((le_mul_of_one_le_right (zero_le_one.trans hl.le) h).trans hu)
  refine le_antisymm ?_ (gainRank_nonneg hY i)
  obtain ⟨B,hB⟩ := gainRank_integral hY i
  rw [hB] at ht ⊢
  have hlt : B < 1 := by exact_mod_cast ht
  exact_mod_cast (show B ≤ 0 by omega)

/-- The paired boundary test at any rate covered by the actual paired witness. -/
theorem boundary_arm_paired {M v : ℕ} {b η : ℝ} {Y : Word} (hM : 3 ≤ M) (hM' : M ≤ 5)
    (hYp : PositiveHost Y) (hY : Bounded M Y) (h2 : profile (some Y) 2 = 2)
    (ho : OrdinaryCondition Y) (hv : M+1 ≤ v) (hb : b ∈ Icc 0 (boundaryTop M : ℝ))
    (hη : η ≤ if M=3 then (3:ℝ)/4 else 1/2)
    (hl : pathRate b < witnessRate M Y v) (hq : M+1 ≤ pathCut M b Y) :
    0 ≤ pairedArmTerm M b η (witnessRate M Y v) Y (M+1) ∨ GainException M b Y (M+1) := by
  let l := witnessRate M Y v
  let R := pairedArmRate b η l
  let s := realRatio Y (M-1)
  have ht : 1 ≤ pathRate b := by
    simpa only [pathRate_zero] using pathRate_mono (u := 0) le_rfl hb.1
  have hl₁ := ht.trans_lt hl
  have hsup := hv.trans (witness_in_support (by omega : M<v) hl₁)
  have hYn := hYp.sum_pos (by rintro rfl; simp at hsup)
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hb.1,hb.2.trans (top_le_one M)⟩
  have hL : l ≤ realRatio Y M :=
    (witnessRate_chain (by omega : M < M+1) hv Y).1.trans
      (witnessRate_le_cumulativeRatio (by omega : M < M+1) (by omega) Y)
  have hη₁ : η ≤ 1 := hη.trans (by split_ifs <;> norm_num)
  have hR : R ≤ s := by
    refine (show R ≤ l from ?_).trans
      (hL.trans (realRatio_anti Y (by omega : M-1≤M)))
    have hh := mul_le_of_le_one_right (sub_nonneg.mpr hl.le) hη₁
    unfold R pairedArmRate
    linarith only [hh]
  by_cases h : 1 ≤ s * profile (some Y) M - profile (some Y) (M+1)
  · left
    rw [pairedArmTerm, ite_eq_left hq]
    exact front_large_slack hM hY hb.1 hR h
  · have hrow := floor_row_of_host hM hY h2 ho hsup (lt_of_not_ge h)
    have hs (h4 : 4≤M) : R ≤ pairedArmRate b (1/2) (realRatio Y M) := by
      have he : η ≤ (1:ℝ)/2 := by simpa [show M≠3 by omega] using hη
      unfold R pairedArmRate
      exact add_le_add le_rfl
        (mul_le_mul he (sub_le_sub_right hL _) (sub_nonneg.mpr hl.le) (by norm_num))
    have hf := front_paired_row hM hM' hY h2 hYn hb' hs (checked_floor_row hM hM' hrow).1
    rcases hf with hf | hf
    · left
      rw [pairedArmTerm, ite_eq_left hq]
      exact hf
    · exact Or.inr ⟨rfl,hq,zero_gain_below_one (by omega) (by omega) hY hl₁ hf.1,hf⟩

/-- The single test past the path cut at the boundary of ceilings three to five. -/
theorem boundary_arm_single {M : ℕ} {b : ℝ} {Y : Word} (hM : 3 ≤ M) (hM' : M ≤ 5)
    (hYp : PositiveHost Y) (hY : Bounded M Y) (h2 : profile (some Y) 2 = 2)
    (ho : OrdinaryCondition Y) (hb : b ∈ Icc 0 (boundaryTop M : ℝ))
    (hl : pathRate b < witnessRate M Y (M+1)) (hq : pathCut M b Y < M+1)
    (hpost : SmoothedPost b (pathRate b) (pathCorrection M b) (some Y)) :
    0 ≤ appliedGainCoeff M b (witnessRate M Y (M+1)) Y (M+1) := by
  let p := boundaryRanks M Y
  let l := witnessRate M Y (M+1)
  let r : ℝ := largestWindow M p
  let lo : ℝ := boundaryLower M p
  let s := realRatio Y (M-1)
  have ht : 1 ≤ pathRate b := by
    simpa only [pathRate_zero] using pathRate_mono (u := 0) le_rfl hb.1
  have hl₁ := ht.trans_lt hl
  have hsup := witness_in_support (by omega : M<M+1) hl₁
  have hYn := hYp.sum_pos (by rintro rfl; simp at hsup)
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hb.1,hb.2.trans (top_le_one M)⟩
  have hls : l ≤ s :=
    (witnessRate_le_cumulativeRatio (by omega : M<M+1) (by omega) Y).trans <|
      (by simpa only [Nat.add_sub_cancel] using realRatio_anti Y (show M-1≤M by omega))
  by_cases h : 1 ≤ s * profile (some Y) M - profile (some Y) (M+1)
  · exact front_large_slack hM hY hb.1 hls h
  · have hrow := floor_row_of_host hM hY h2 ho hsup (lt_of_not_ge h)
    have hL : l ≤ r := by
      obtain ⟨i, hi, _, _, he⟩ | ⟨d, hd, hdM, _, he⟩ :=
        witnessRate_attains (zero_lt_one.trans hl₁)
      · have hh := later_ratio_after_pathCut hM hb' hpost (by omega) hq hi
        exact (hl.not_ge (he ▸ hh)).elim
      · change witnessRate M Y (M+1) ≤ r
        rw [← he]
        exact boundary_window_le hM hM' hd hdM Y
    have hd : 0 < profile (some Y) M := (profile_pos_iff Y M).mpr (by omega)
    have hlo : lo ≤ b := by
      have hstep := ordinary_step_after_pathCut hM hb' hpost (by omega) hq
      rw [Nat.add_sub_cancel] at hstep
      have hrank := (div_le_iff₀ hd).mpr hstep
      unfold pathRate at hrank
      unfold lo p boundaryLower
      push_cast
      rw [boundaryRank_real hM' le_rfl Y, boundaryRank_real hM' (by omega : M≤M+1) Y]
      exact max_le hb.1 (by norm_num; linarith only [hrank, path_le_linear hb'])
    exact front_single_row hM hM' hY h2 hYn hb hlo hL (checked_floor_row hM hM' hrow).2

end

end VatterBoundaryArm

#print axioms VatterBoundaryArm.zero_gain_below_one
#print axioms VatterBoundaryArm.boundary_arm_paired
#print axioms VatterBoundaryArm.boundary_arm_single

