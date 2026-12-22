module

public import ArmSignModerate
public import BoundaryArmMain
public import BinaryArmMain
public import HighGain
public import TernaryGain

/-! Right-arm sign assembly for the two-order comparison of Section 5. -/

@[expose] public section


namespace VatterArmSigns

open PowerSeries Set Vatter VatterSigns VatterHigh VatterTernary
open VatterBinaryArm VatterBoundaryArm

noncomputable section

/-- The host, witness, pole and orientation conditions for a paired right arm. -/
structure ArmGainConditions (M : ℕ) (b η : ℝ) (Y : Word) (v : ℕ) : Prop where
  ceiling : 3 ≤ M
  positive : PositiveHost Y
  bounded : Bounded M Y
  rank_two : profile (some Y) 2 = 2
  ordinary : OrdinaryCondition Y
  degree : M < v
  pole : b ∈ Icc 0 (boundaryTop M : ℝ)
  rate : pathRate b < witnessRate M Y v
  order : ∀ u ∈ Icc (0:ℝ) 1, SmoothedOrder u (pathRate u) (pathCorrection M u) (some Y)
  weight : if M=3 then (η=3/4 ∧ IsBinary Y) ∨ η=1/4 else η=1/2
  gaps : M=3 → 3 ∈ Y → ∃ gs : List Word, joinGaps gs = Y ∧
      (∀ H ∈ gs, IsBinary H) ∧ (∀ H ∈ gs, profile (some H) 2 = 2)

theorem ArmGainConditions.weight_bounds {M v : ℕ} {b η : ℝ} {Y : Word}
    (h : ArmGainConditions M b η Y v) :
    0 ≤ η ∧ η ≤ (if M=3 then (3:ℝ)/4 else 1/2) := by
  have hw := h.weight
  by_cases hM : M=3
  · simp only [hM, ite_true] at hw ⊢
    obtain ⟨rfl,_⟩ | rfl := hw <;> norm_num
  · simp only [hM, ite_false] at hw ⊢
    rw [hw]
    norm_num

private theorem pairRate_mono {b η l r : ℝ} (hη : 0 ≤ η) (h : l ≤ r) :
    pairedArmRate b η l ≤ pairedArmRate b η r := by
  unfold pairedArmRate
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hη)

private theorem pairRate_weight_mono {b η θ l : ℝ} (hη : η ≤ θ) (h : pathRate b ≤ l) :
    pairedArmRate b η l ≤ pairedArmRate b θ l := by
  unfold pairedArmRate
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr h))

private theorem small_sign {M v j : ℕ} {b η : ℝ} {Y : Word}
    (h : ArmGainConditions M b η Y v) (hj : j ≤ M) :
    0 ≤ pairedArmTerm M b η (witnessRate M Y v) Y j := by
  obtain ⟨hη₀,hη₁⟩ := h.weight_bounds
  have hη : η ≤ 1 := hη₁.trans (by split_ifs <;> norm_num)
  have h0 := early_appliedGain_nonneg h.degree hj h.bounded h.pole.1
  rw [pairedArmTerm]
  split_ifs
  · have hr := pairRate_weight_mono hη h.rate.le
    exact h0.trans (appliedGainCoeff_antitone h.pole.1 h.bounded j
      (by simpa [pairedArmRate] using hr))
  · exact mul_nonneg hη₀ h0

private theorem no_binary_has_three {Y : Word} (hYp : PositiveHost Y)
    (hY : Bounded 3 Y) (hN : ¬IsBinary Y) : 3 ∈ Y := by
  by_contra hh
  apply hN
  intro a ha
  have h₁ := hYp a ha
  have h₂ := hY a ha
  have h₃ : a ≠ 3 := by rintro rfl; exact hh ha
  omega

private theorem general_weight {M v : ℕ} {b η : ℝ} {Y : Word}
    (h : ArmGainConditions M b η Y v) (hcase : ¬(M=3 ∧ IsBinary Y)) :
    η = if M=3 then (1:ℝ)/4 else 1/2 := by
  have hw := h.weight
  by_cases hM : M=3
  · rw [ite_eq_left hM] at hw ⊢
    exact hw.resolve_left (fun he => hcase ⟨hM,he.2⟩)
  · simpa [hM] using hw

private theorem upper_single_sign {M v j : ℕ} {b η : ℝ} {Y : Word}
    (h : ArmGainConditions M b η Y v) (hj : M < j) (hjv : j ≤ v)
    (hq : pathCut M b Y < j) :
    0 ≤ pairedArmTerm M b η (witnessRate M Y v) Y j := by
  have hl := witnessRate_antitone hj hjv Y
  have ht := h.rate.trans_le hl
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨h.pole.1,h.pole.2.trans (boundaryTop_le_one M)⟩
  have hpost := path_smoothedPost (by have := h.ceiling; omega) h.order hb'
  have hres : 0 ≤ appliedGainCoeff M b (witnessRate M Y j) Y j := by
    by_cases hsmall : j = M+1 ∧ M ≤ 5
    · obtain ⟨rfl,hm⟩ := hsmall
      exact boundary_arm_single h.ceiling hm h.positive h.bounded h.rank_two h.ordinary
        h.pole ht hq hpost
    · obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hj.le
      have hg : 2≤g ∨ (g=1 ∧ 6≤M) := by omega
      have hsup := witness_in_support hj ((pathRate_ge_one h.pole.1).trans_lt ht)
      exact moderate_gain (solo := true) h.ceiling hg h.positive h.bounded
        (by omega : 0 < Y.sum) h.order h.pole ht (single_cutoff h.ceiling hj h.pole hpost hq)
        (fun _ => pathCoeff_nonpos_after_cut h.ceiling hb' hq)
  rw [pairedArmTerm, ite_eq_right (by omega : ¬j ≤ pathCut M b Y)]
  exact mul_nonneg h.weight_bounds.1
    (hres.trans (appliedGainCoeff_antitone h.pole.1 h.bounded j hl))

private theorem moderate_pair_sign {M v j : ℕ} {b η : ℝ} {Y : Word}
    (h : ArmGainConditions M b η Y v) (hj : M < j) (hjv : j ≤ v)
    (hq : j ≤ pathCut M b Y) (hs : ¬(j=M+1 ∧ M≤5))
    (hcase : ¬(M=3 ∧ IsBinary Y)) (hcut : witnessRate M Y j ≤ auxiliaryCutoff M) :
    0 ≤ pairedArmTerm M b η (witnessRate M Y v) Y j := by
  have hl := witnessRate_antitone hj hjv Y
  have ht := h.rate.trans_le hl
  have hsup := witness_in_support hj ((pathRate_ge_one h.pole.1).trans_lt ht)
  have heta := general_weight h hcase
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hj.le
  have hg : 2≤g ∨ (g=1 ∧ 6≤M) := by omega
  have hres := moderate_gain (solo := false) h.ceiling hg h.positive h.bounded
    (by omega : 0<Y.sum) h.order h.pole ht hcut (fun he => by cases he)
  rw [pairedArmTerm, ite_eq_left hq]
  rw [← heta] at hres
  exact hres.trans (appliedGainCoeff_antitone h.pole.1 h.bounded _
    (pairRate_mono h.weight_bounds.1 hl))

private theorem large_pair_sign {M v j : ℕ} {b η : ℝ} {Y : Word}
    (h : ArmGainConditions M b η Y v) (hj : M < j) (hjv : j ≤ v)
    (hq : j ≤ pathCut M b Y) (hcase : ¬(M=3 ∧ IsBinary Y))
    (hcut : auxiliaryCutoff M ≤ witnessRate M Y j) :
    0 ≤ pairedArmTerm M b η (witnessRate M Y v) Y j ∨ GainException M b Y j := by
  have hsup := witness_in_support h.degree ((pathRate_ge_one h.pole.1).trans_lt h.rate)
  have heta := general_weight h hcase
  by_cases hthree : M=3
  · subst M
    have hN : ¬IsBinary Y := fun hh => hcase ⟨rfl,hh⟩
    have hmem := no_binary_has_three h.positive h.bounded hN
    obtain ⟨gs,hjoin,hbin,h2⟩ := h.gaps rfl hmem
    have hb : b ∈ Icc (0:ℝ) (2/3) := by simpa [boundaryTop] using h.pole
    have hrate : (89:ℝ)/50 ≤ witnessRate 3 Y j := by
      simpa [auxiliaryCutoff] using hcut
    have hres := ternary_paired_gain_at_witness h.bounded hmem hjoin hbin h2 hb hj hjv hrate
    left
    rw [pairedArmTerm, ite_eq_left hq]
    convert hres using 2
    simp [heta, pairedArmRate, ternaryPairedRate]
    ring
  · have hM : 4 ≤ M := by have := h.ceiling; omega
    have hb : b ∈ Icc (0:ℝ) 1 := by simpa [boundaryTop,hthree] using h.pole
    have hlr : (73:ℝ)/40 ≤ witnessRate M Y j := by
      simpa [auxiliaryCutoff,hthree] using hcut
    obtain hpos | ⟨he,h₁,h₂⟩ := larger_paired_gain_at_witness hM hj hjv h.positive h.bounded
      (by omega : 0 < Y.sum) hb hlr
    · left
      rw [pairedArmTerm, ite_eq_left hq]
      convert hpos using 2
      simp [heta, hthree, pairedArmRate, pairedHighRate]
      ring
    · subst j
      exact Or.inr ⟨rfl,hq,zero_gain_below_one (by omega) h.degree h.bounded
        ((pathRate_ge_one h.pole.1).trans_lt h.rate) h₁,h₁,h₂⟩

/-- Full paired right-arm signs of Lemma 5.1. -/
theorem paired_gain_signs {M v : ℕ} {b η : ℝ} {Y : Word}
    (h : ArmGainConditions M b η Y v) : PairedGainSigns M b η (witnessRate M Y v) Y v := by
  intro j hjv hNE
  by_cases hj : j ≤ M
  · exact small_sign h hj
  have hj' : M < j := lt_of_not_ge hj
  by_cases hq : j ≤ pathCut M b Y
  · by_cases hsmall : j=M+1 ∧ M≤5
    · obtain ⟨rfl,hM⟩ := hsmall
      exact (boundary_arm_paired h.ceiling hM h.positive h.bounded h.rank_two h.ordinary hjv
        h.pole h.weight_bounds.2 h.rate hq).resolve_right hNE
    · by_cases hbin : M=3 ∧ IsBinary Y
      · obtain ⟨rfl,hY⟩ := hbin
        have hb : b ∈ Icc (0:ℝ) (2/3) := by simpa [boundaryTop] using h.pole
        have hpos := binary_arm_paired hY hb h.rate (by omega : 5≤j) hjv
        have hη : η ≤ (3:ℝ)/4 := by simpa using h.weight_bounds.2
        rw [pairedArmTerm, ite_eq_left hq]
        exact hpos.trans (appliedGainCoeff_antitone hb.1 h.bounded _
          (pairRate_weight_mono hη h.rate.le))
      · by_cases hcut : witnessRate M Y j ≤ auxiliaryCutoff M
        · exact moderate_pair_sign h hj' hjv hq hsmall hbin hcut
        · exact (large_pair_sign h hj' hjv hq hbin (le_of_not_ge hcut)).resolve_right hNE
  · exact upper_single_sign h hj' hjv (by omega)

/-- Full single right-arm signs of Lemma 5.1. -/
theorem single_gain_signs {Y : Word} {b : ℝ} {v : ℕ} (hY : IsBinary Y)
    (hv : 3 < v) (hb : b ∈ Icc (2/3 : ℝ) 1)
    (hl : pathRate b < witnessRate 3 Y v) :
    SingleGainSigns 3 b (witnessRate 3 Y v) Y v :=
  binary_arm_single hY (by omega) hb hl

end

end VatterArmSigns

#print axioms VatterArmSigns.paired_gain_signs
#print axioms VatterArmSigns.single_gain_signs

