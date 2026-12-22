module

public import AppliedGain

/-! The gain and neighbouring-term statements used in Section 5. -/

@[expose] public section


namespace Vatter

open PowerSeries
noncomputable section

/-- The comparison rate assigned to the right arm of a paired order. -/
def pairedArmRate (b η l : ℝ) : ℝ := pathRate b + η * (l - pathRate b)

/-- The right-arm coefficient in the two-order sum, with its cut built in. -/
def pairedArmTerm (M : ℕ) (b η l : ℝ) (Y : Word) (j : ℕ) : ℝ :=
  if j ≤ pathCut M b Y then appliedGainCoeff M b (pairedArmRate b η l) Y j
  else η * appliedGainCoeff M b l Y j

/-- The single exception permitted by the paired gain comparison. -/
def GainException (M : ℕ) (b : ℝ) (Y : Word) (j : ℕ) : Prop :=
  j = M + 1 ∧ j ≤ pathCut M b Y ∧
    (∀ i < M, coeff i (gain M Y) = 0) ∧
    coeff M (gain M Y) = 1 ∧ coeff (M + 1) (gain M Y) = 1

/-- The gain sign in a single order through its last checked degree. -/
def SingleGainSigns (M : ℕ) (b l : ℝ) (Y : Word) (v : ℕ) : Prop :=
  ∀ j ≤ v, 0 ≤ appliedGainCoeff M b l Y j

/-- The gain sign in a paired order, except at the exceptional coefficient. -/
def PairedGainSigns (M : ℕ) (b η l : ℝ) (Y : Word) (v : ℕ) : Prop :=
  ∀ j ≤ v, ¬GainException M b Y j → 0 ≤ pairedArmTerm M b η l Y j

/-- The neighbouring terms compensate the exception, with the upper end truncated at `v`. -/
def NeighbourPayment (M : ℕ) (b η l : ℝ) (H Y : Word) (n v : ℕ) : Prop :=
  GainException M b Y (M + 1) → M + 1 ≤ v →
    0 ≤ ∑ j ∈ Finset.Icc M (min (M + 2) v),
      pathCharge M b H (n - j) * pairedArmTerm M b η l Y j

end

end Vatter
