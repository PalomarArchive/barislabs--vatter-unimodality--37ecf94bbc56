module

public import HighExceptions
public import AuxiliaryGain

/-! Section 8.3 on actual hosts with the auxiliary gain bound supplied by Section 6.3. -/

@[expose] public section


namespace VatterHigh

open PowerSeries Vatter

noncomputable section

/-- The large-witness paired test at ceilings at least four. -/
theorem larger_paired_gain {M j : ℕ} {b R : ℝ} {Y : Word}
    (hM : 4 ≤ M) (hj : M < j) (hYp : PositiveHost Y) (hY : Bounded M Y)
    (hYsum : 0 < Y.sum) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hLarge : (73 / 40 : ℝ) ≤ witnessRate M Y j)
    (hR : R ≤ pairedHighRate b (witnessRate M Y j)) :
    0 ≤ appliedGainCoeff M b R Y j ∨
      (j = M+1 ∧ gainRank M Y M = 1 ∧ gainRank M Y j = 1) := by
  have hmono := appliedGainCoeff_antitone hb.1 hY j hR
  have hAux : (33 / 40 : ℝ) * (∑ r ∈ Finset.range j, gainRank M Y r) ≤ gainRank M Y j := by
    have hc : auxiliaryCutoff M ≤ witnessRate M Y j := by
      simpa [auxiliaryCutoff, show M ≠ 3 by omega] using hLarge
    have ha := auxiliary_gain_lower (by omega : 3 ≤ M) hj le_rfl hYp hY hc
    convert ha using 1
    norm_num [auxiliaryCutoff, show M ≠ 3 by omega]
  by_cases hlate : M+3 ≤ j
  · exact Or.inl ((high_smooth_late hM hY hb hlate hLarge hAux).trans hmono)
  rcases (show j=M+1 ∨ j=M+2 by omega) with rfl | rfl
  · rcases high_smooth_gap_one hM hY hb hLarge with h | h
    · exact Or.inl (h.trans hmono)
    · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ((high_smooth_gap_two hM hY hYsum hb hLarge hAux).trans hmono)

/-- The exact actual-host test at the later paired witness rate. -/
theorem larger_paired_gain_at_witness {M j v : ℕ} {b : ℝ} {Y : Word}
    (hM : 4 ≤ M) (hj : M < j) (hjv : j ≤ v) (hYp : PositiveHost Y) (hY : Bounded M Y)
    (hYsum : 0 < Y.sum) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hLarge : (73 / 40 : ℝ) ≤ witnessRate M Y j) :
    0 ≤ appliedGainCoeff M b (pairedHighRate b (witnessRate M Y v)) Y j ∨
      (j = M+1 ∧ gainRank M Y M = 1 ∧ gainRank M Y j = 1) := by
  apply larger_paired_gain hM hj hYp hY hYsum hb hLarge
  unfold pairedHighRate
  have hw := witnessRate_antitone hj hjv Y
  linarith only [hw]

end

end VatterHigh

#print axioms VatterHigh.larger_paired_gain
#print axioms VatterHigh.larger_paired_gain_at_witness

