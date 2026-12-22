module

public import PairInterface

/-! Affine combination and localisation of the exceptional rank in the paired sum. -/

@[expose] public section

namespace Vatter

noncomputable section

/-- The two rates combine into the paired comparison on the initial segment. -/
theorem pairedArmTerm_eq_add (M : ℕ) (b η l : ℝ) (Y : Word) (j : ℕ) :
    pairedArmTerm M b η l Y j = η * appliedGainCoeff M b l Y j +
      if j ≤ pathCut M b Y then (1 - η) * pathGainCoeff M b Y j else 0 := by
  unfold pairedArmTerm
  split_ifs
  · rw [← appliedGainCoeff_at_pathRate]
    cases j with
    | zero => simp
    | succ j =>
      rw [appliedGainCoeff_succ, appliedGainCoeff_succ, appliedGainCoeff_succ]
      unfold pairedArmRate
      ring
  · rw [add_zero]

/-- Extending the smaller range by zeros gives the paired weighted sum. -/
theorem paired_arm_sum_eq (M : ℕ) (b η l : ℝ) (H Y : Word) (n v : ℕ) :
    ∑ j ∈ Finset.range (v + 1), pathCharge M b H (n - j) * pairedArmTerm M b η l Y j =
      η * (∑ j ∈ Finset.range (v + 1), pathCharge M b H (n - j) *
        appliedGainCoeff M b l Y j) +
      (1 - η) * (∑ j ∈ Finset.range (min v (pathCut M b Y) + 1),
        pathCharge M b H (n - j) * pathGainCoeff M b Y j) := by
  have hr : (Finset.range (v + 1)).filter (· ≤ pathCut M b Y) =
      Finset.range (min v (pathCut M b Y) + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [pairedArmTerm_eq_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_ite, mul_zero, ← Finset.sum_filter, hr, mul_left_comm]

/-- The local neighbouring payment makes the entire paired arm sum nonnegative. -/
theorem paired_arm_sum_nonneg {M n v : ℕ} {b η l : ℝ} {H Y : Word}
    (hZ : ∀ i, 0 ≤ pathCharge M b H i) (hGain : PairedGainSigns M b η l Y v)
    (hNear : NeighbourPayment M b η l H Y n v) :
    0 ≤ ∑ j ∈ Finset.range (v + 1), pathCharge M b H (n - j) * pairedArmTerm M b η l Y j := by
  let S := Finset.Icc M (min (M + 2) v)
  by_cases h : GainException M b Y (M + 1) ∧ M + 1 ≤ v
  · have hsub : S ⊆ Finset.range (v + 1) := by
      intro j hj
      obtain ⟨_, hupper⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    refine (hNear h.1 h.2).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    intro j hj hjS
    have hjv : j ≤ v := by have := Finset.mem_range.mp hj; omega
    apply mul_nonneg (hZ _) (hGain _ hjv ?_)
    intro he
    exact hjS (Finset.mem_Icc.mpr (by have := he.1; omega))
  · apply Finset.sum_nonneg
    intro j hj
    have hjv : j ≤ v := by have := Finset.mem_range.mp hj; omega
    apply mul_nonneg (hZ _) (hGain _ hjv ?_)
    intro he
    have hj' := he.1
    subst j
    exact h ⟨he, hjv⟩

end

end Vatter
