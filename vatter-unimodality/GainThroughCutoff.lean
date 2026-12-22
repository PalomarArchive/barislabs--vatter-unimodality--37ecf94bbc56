module

public import GainWitness

/-! Applying the band certificate at the actual witness and at the original witness rank. -/

@[expose] public section


namespace Vatter

open Set VatterSigns VatterGain VatterExpansion

noncomputable section

/-- The paired test rate, with the quarter weight at ceiling three. -/
def pairedGainRate (M : ℕ) (b l : ℝ) : ℝ :=
  pathRate b + (if M = 3 then 1 / 4 else 1 / 2) * (l - pathRate b)

theorem pairedGainRate_mono (M : ℕ) (b : ℝ) : Monotone (pairedGainRate M b) := by
  intro l r h
  unfold pairedGainRate
  have hweight : 0 ≤ (if M = 3 then (1 / 4 : ℝ) else 1 / 2) := by split <;> norm_num
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hweight)

/-- A rate in the manuscript's band has either a curve pole or the pole one. -/
theorem gain_parameter_exists {M : ℕ} {b l : ℝ} (hb : b ∈ Icc 0 1)
    (hb₃ : M = 3 → b ≤ 2 / 3) (hl : pathRate b < l) (hlc : l ≤ auxiliaryCutoff M) :
    ∃ p : GainParameters, p.b = b ∧ 1 + p.c = l ∧ Domain (M == 3) p := by
  have hb' : b ≤ if (M == 3) then (2 / 3 : ℝ) else 1 := by
    by_cases h : M = 3
    · simpa [h] using hb₃ h
    · simpa [h] using hb.2
  have hc : l - 1 ≤ if (M == 3) then (39 / 50 : ℝ) else 33 / 40 := by
    by_cases h : M = 3 <;> simp [h, auxiliaryCutoff] at hlc ⊢ <;> linarith
  by_cases hlow : l ≤ (33 : ℝ) / 20
  · have h1 : pathRate 1 = 33 / 20 := by norm_num [pathRate, path]
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc hb.2 continuous_pathRate.continuousOn
      (show l ∈ Icc (pathRate b) (pathRate 1) from ⟨hl.le, h1.symm ▸ hlow⟩)
    refine ⟨⟨z, b, l - 1⟩, rfl, by dsimp; ring, ?_⟩
    refine ⟨hb.1.trans hz.1, hz.2, hb.1, hz.1, hb', hc, Or.inl ?_⟩
    unfold pathRate at he
    dsimp
    linarith only [he]
  · refine ⟨⟨1, b, l - 1⟩, rfl, by dsimp; ring, ?_⟩
    exact ⟨zero_le_one, le_rfl, hb.1, hb.2, hb', hc, Or.inr ⟨rfl, by dsimp; linarith⟩⟩

private theorem band_testRate_eq (M : ℕ) (solo : Bool) (p : GainParameters) :
    testRate (M == 3) solo p =
      if solo then 1 + p.c else pairedGainRate M p.b (1 + p.c) := by
  cases solo <;> simp [testRate, pairedGainRate, pathRate]

/-- The two gain signs at every actual witness through the cutoff in the general band. -/
theorem actual_gain_through_cutoff {M g : ℕ} {Y : Word} {b : ℝ} {solo : Bool}
    (hM : 3 ≤ M) (hg : 2 ≤ g ∨ g = 1 ∧ 6 ≤ M) (hYp : PositiveHost Y) (hY : Bounded M Y)
    (hYn : 0 < Y.sum) (hb : b ∈ Icc 0 1) (hb₃ : M = 3 → b ≤ 2 / 3)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, SmoothedOrder u (pathRate u) (pathCorrection M u) (some Y))
    (hRate : pathRate b < witnessRate M Y (M + g))
    (hlc : witnessRate M Y (M + g) ≤ auxiliaryCutoff M)
    (hSingle : solo = true → pathCoeff M b (some Y) (M + g) ≤ 0) :
    0 ≤ appliedGainCoeff M b (if solo then witnessRate M Y (M + g)
      else pairedGainRate M b (witnessRate M Y (M + g))) Y (M + g) := by
  obtain ⟨p, rfl, hl, hDom⟩ := gain_parameter_exists hb hb₃ hRate hlc
  rw [← hl] at hRate hlc
  have hW := actual_gain_witness hDom hM hg hYp hY hYn hG hl hRate hlc hSingle
  have hs := actual_gain_nonneg hDom hM hg hYn hY hRate hW hSingle
  rw [band_testRate_eq, hl] at hs
  exact hs

theorem paired_gain_through_cutoff {M g : ℕ} {Y : Word} {b : ℝ}
    (hM : 3 ≤ M) (hg : 2 ≤ g ∨ g = 1 ∧ 6 ≤ M) (hYp : PositiveHost Y) (hY : Bounded M Y)
    (hYn : 0 < Y.sum) (hb : b ∈ Icc 0 1) (hb₃ : M = 3 → b ≤ 2 / 3)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, SmoothedOrder u (pathRate u) (pathCorrection M u) (some Y))
    (hRate : pathRate b < witnessRate M Y (M + g))
    (hlc : witnessRate M Y (M + g) ≤ auxiliaryCutoff M) :
    0 ≤ appliedGainCoeff M b (pairedGainRate M b (witnessRate M Y (M + g))) Y (M + g) :=
  actual_gain_through_cutoff (solo := false) hM hg hYp hY hYn hb hb₃ hG hRate hlc (by simp)

theorem single_gain_through_cutoff {M g : ℕ} {Y : Word} {b : ℝ}
    (hM : 3 ≤ M) (hg : 2 ≤ g ∨ g = 1 ∧ 6 ≤ M) (hYp : PositiveHost Y) (hY : Bounded M Y)
    (hYn : 0 < Y.sum) (hb : b ∈ Icc 0 1) (hb₃ : M = 3 → b ≤ 2 / 3)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, SmoothedOrder u (pathRate u) (pathCorrection M u) (some Y))
    (hRate : pathRate b < witnessRate M Y (M + g))
    (hlc : witnessRate M Y (M + g) ≤ auxiliaryCutoff M)
    (hSingle : pathCoeff M b (some Y) (M + g) ≤ 0) :
    0 ≤ appliedGainCoeff M b (witnessRate M Y (M + g)) Y (M + g) :=
  actual_gain_through_cutoff (solo := true) hM hg hYp hY hYn hb hb₃ hG hRate hlc (fun _ => hSingle)

/-- Replacing the earlier witness by the original later witness weakens either required test. -/
theorem gain_testRate_at_v {M j v : ℕ} {Y : Word} {b : ℝ} (hj : M < j) (hjv : j ≤ v)
    (hb : 0 ≤ b) (hY : Bounded M Y) (solo : Bool)
    (hn : 0 ≤ appliedGainCoeff M b (if solo then witnessRate M Y j
      else pairedGainRate M b (witnessRate M Y j)) Y j) :
    0 ≤ appliedGainCoeff M b (if solo then witnessRate M Y v
      else pairedGainRate M b (witnessRate M Y v)) Y j := by
  apply hn.trans (appliedGainCoeff_antitone hb hY j ?_)
  have hr := witnessRate_antitone hj hjv Y
  cases solo with
  | false => exact pairedGainRate_mono M b hr
  | true => exact hr

end

end Vatter
