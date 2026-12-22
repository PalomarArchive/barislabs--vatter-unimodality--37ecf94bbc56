module

public import GainThroughCutoff
public import PairInterface
public import BoundaryFormulas

/-! Selecting the actual parameter of the finite gain inequalities. -/

@[expose] public section


namespace VatterArmSigns

open PowerSeries Set Vatter VatterSigns VatterGain VatterExpansion

noncomputable section

theorem boundaryTop_le_one (M : ℕ) : (boundaryTop M : ℝ) ≤ 1 := by
  unfold boundaryTop
  split_ifs <;> norm_num

theorem pathRate_ge_one {b : ℝ} (hb : 0 ≤ b) : 1 ≤ pathRate b := by
  simpa only [pathRate_zero] using pathRate_mono (u := 0) le_rfl hb

private theorem pole_bound_three {M : ℕ} {b : ℝ} (hb : b ∈ Icc 0 (boundaryTop M : ℝ))
    (h : M = 3) : b ≤ 2/3 := by
  simpa [h, boundaryTop] using hb.2

theorem auxiliary_parameters {M : ℕ} {b l : ℝ} (hb : b ∈ Icc 0 (boundaryTop M : ℝ))
    (hl : pathRate b < l) (hc : l ≤ auxiliaryCutoff M) :
    ∃ z, Domain (M == 3) ⟨z,b,l-1⟩ := by
  obtain ⟨⟨z, b', c⟩, rfl, he, h⟩ := gain_parameter_exists
    ⟨hb.1, hb.2.trans (boundaryTop_le_one M)⟩ (pole_bound_three hb) hl hc
  change 1 + c = l at he
  rw [show l-1 = c by linarith only [he]]
  exact ⟨z, h⟩

/-- The general comparison at local rates up to the auxiliary cutoff. -/
theorem moderate_gain {M g : ℕ} {b : ℝ} {Y : Word} {solo : Bool}
    (hM : 3 ≤ M) (hg : 2 ≤ g ∨ (g=1 ∧ 6≤M))
    (hYp : PositiveHost Y) (hY : Bounded M Y) (hYn : 0 < Y.sum)
    (hG : ∀ u ∈ Icc (0:ℝ) 1, SmoothedOrder u (pathRate u) (pathCorrection M u) (some Y))
    (hb : b ∈ Icc 0 (boundaryTop M : ℝ))
    (hl : pathRate b < witnessRate M Y (M+g)) (hc : witnessRate M Y (M+g) ≤ auxiliaryCutoff M)
    (hs : solo = true → pathCoeff M b (some Y) (M+g) ≤ 0) :
    let l := witnessRate M Y (M+g)
    let eta : ℝ := if M=3 then 1/4 else 1/2
    let R := if solo then l else pairedArmRate b eta l
    0 ≤ appliedGainCoeff M b R Y (M+g) := by
  exact actual_gain_through_cutoff hM hg hYp hY hYn
    ⟨hb.1, hb.2.trans (boundaryTop_le_one M)⟩ (pole_bound_three hb) hG hl hc hs

/-- The local witness in a single test always falls inside the auxiliary range. -/
theorem single_cutoff {M j : ℕ} {Y : Word} {b : ℝ} (hM : 3 ≤ M) (hj : M < j)
    (hb : b ∈ Icc 0 (boundaryTop M : ℝ))
    (hpost : SmoothedPost b (pathRate b) (pathCorrection M b) (some Y))
    (hq : pathCut M b Y < j) :
    witnessRate M Y j ≤ auxiliaryCutoff M := by
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hb.1, hb.2.trans (boundaryTop_le_one M)⟩
  have h := witnessRate_le_single_cap hM hj hb' hpost hq
  have ht := path_le_linear hb'
  unfold pathRate at h
  by_cases hthree : M=3
  · have hb₃ := pole_bound_three hb hthree
    simp [auxiliaryCutoff,hthree] at h ⊢
    linarith only [h,ht,hb₃]
  · simp [auxiliaryCutoff,hthree]
    linarith only [h,ht,hb'.2]

end

end VatterArmSigns

#print axioms VatterArmSigns.auxiliary_parameters
#print axioms VatterArmSigns.moderate_gain
#print axioms VatterArmSigns.single_cutoff

