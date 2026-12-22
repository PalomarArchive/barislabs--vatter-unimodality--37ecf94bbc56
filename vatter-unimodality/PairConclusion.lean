module

public import OrderBound
public import PairedSums

/-! Conditional completion of Section 5, with both ordered contributions. -/

@[expose] public section

namespace Vatter

open Set
noncomputable section

/-- The paired signs make both inner sums nonnegative, contradicting their weighted sum. -/
theorem paired_order_contradiction {M k : ℕ} (hM : 3 ≤ M) {b η : ℝ} (hb : b ∈ Icc 0 1)
    (hη₀ : 0 < η) (hη₁ : η < 1) {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y)
    (hH₁ : 0 < H.sum) (hY₁ : 0 < Y.sum) (hLH : LeftArmSigns M b H) (hLY : LeftArmSigns M b Y)
    (hR : HighRectangle M b H Y k) (hR' : HighRectangle M b Y H k)
    (hGY : PairedGainSigns M b η (witnessRate M Y (k - pathCut M b H)) Y (k - pathCut M b H))
    (hGH : PairedGainSigns M b (1 - η) (witnessRate M H (k - pathCut M b Y)) H
      (k - pathCut M b Y))
    (hNY : NeighbourPayment M b η (witnessRate M Y (k - pathCut M b H)) H Y (k + 1)
      (k - pathCut M b H))
    (hNH : NeighbourPayment M b (1 - η) (witnessRate M H (k - pathCut M b Y)) Y H (k + 1)
      (k - pathCut M b Y)) : False := by
  have hy := ordered_sum_neg hM hb hH hY hH₁ hY₁ hLH hR
  have hh := ordered_sum_neg hM hb hY hH hY₁ hH₁ hLY hR'
  have hy' := paired_arm_sum_nonneg hLH.charge hGY hNY
  have hh' := paired_arm_sum_nonneg hLY.charge hGH hNH
  rw [paired_arm_sum_eq] at hy' hh'
  rw [sub_sub_cancel] at hh'
  have hyneg := mul_neg_of_pos_of_neg hη₀ hy
  have hhneg := mul_neg_of_pos_of_neg (sub_pos.mpr hη₁) hh
  linarith only [hy', hh', hyneg, hhneg]

/-- A single interior order is enough when its actual witness attains all single gain signs. -/
theorem SplitFailure.single_gain_contradiction {M k : ℕ} {b : ℝ} {X H Y : Word}
    (hF : SplitFailure M b (H ++ M :: Y) k) (hM : 3 ≤ M) (hb : b ∈ Icc 0 1)
    (hL : LighterHypotheses X) (hH : Bounded M H) (hY : Bounded M Y)
    (hHp : PositiveHost H) (hYp : PositiveHost Y) (hHn : H ≠ []) (hYn : Y ≠ [])
    (hw : (H ++ M :: Y).sum ≤ X.sum)
    (hSigns : SingleGainSigns M b (witnessRate M Y (k - pathCut M b H)) Y
      (k - pathCut M b H)) : False :=
  single_order_contradiction hM hb hH hY (hHp.sum_pos hHn)
    (leftArmSigns_of_lighter hM hb hL hH hHp hHn hw)
    (hF.high_rectangle hM hb hL hH hY hHp hYp hHn hYn hw) hSigns

/-- An actual failure yields high witnesses in both orders of the same interior maximum. -/
theorem SplitFailure.paired_gain_contradiction {M k : ℕ} {b η : ℝ} {X H Y : Word}
    (hF : SplitFailure M b (H ++ M :: Y) k) (hM : 3 ≤ M) (hb : b ∈ Icc 0 1)
    (hη₀ : 0 < η) (hη₁ : η < 1) (hL : LighterHypotheses X)
    (hH : Bounded M H) (hY : Bounded M Y) (hHp : PositiveHost H) (hYp : PositiveHost Y)
    (hHn : H ≠ []) (hYn : Y ≠ []) (hw : (H ++ M :: Y).sum ≤ X.sum)
    (hGY : PairedGainSigns M b η (witnessRate M Y (k - pathCut M b H)) Y (k - pathCut M b H))
    (hGH : PairedGainSigns M b (1 - η) (witnessRate M H (k - pathCut M b Y)) H
      (k - pathCut M b Y))
    (hNY : NeighbourPayment M b η (witnessRate M Y (k - pathCut M b H)) H Y (k + 1)
      (k - pathCut M b H))
    (hNH : NeighbourPayment M b (1 - η) (witnessRate M H (k - pathCut M b Y)) Y H (k + 1)
      (k - pathCut M b Y)) : False := by
  have hw' : (Y ++ M :: H).sum ≤ X.sum := by simp at hw ⊢; omega
  exact paired_order_contradiction hM hb hη₀ hη₁ hH hY (hHp.sum_pos hHn) (hYp.sum_pos hYn)
    (leftArmSigns_of_lighter hM hb hL hH hHp hHn hw)
    (leftArmSigns_of_lighter hM hb hL hY hYp hYn hw')
    (hF.high_rectangle hM hb hL hH hY hHp hYp hHn hYn hw)
    (hF.high_rectangle_of_series_eq (hostSeries_max_swap hH hY) hM hb hL hY hH
      hYp hHp hYn hHn hw') hGY hGH hNY hNH

end

end Vatter
