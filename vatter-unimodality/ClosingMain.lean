module

public import ClosingGaps
public import PairConclusion
public import ArmSignMain

/-! The two ordered gain comparisons rule out a failure at an actual maximum. -/

@[expose] public section

namespace Vatter

open Set VatterSigns VatterTernary VatterArmSigns

private theorem armSigns_at_high {M k : ℕ} {b η : ℝ} {X H Y : Word}
    (hR : HighRectangle M b H Y k) (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hL : LighterHypotheses X) (hYp : PositiveHost Y) (hY : Bounded M Y)
    (hYnc : ¬ ConstantProfile Y) (hw : (H ++ M :: Y).sum ≤ X.sum)
    (hη : if M = 3 then (η = 3/4 ∧ IsBinary Y) ∨ η = 1/4 else η = 1/2)
    (hgap : M = 3 → PaymentTernaryGaps Y) :
    PairedGainSigns M b η (witnessRate M Y (k - pathCut M b H)) Y (k - pathCut M b H) := by
  have hwY : Y.sum < X.sum := by simp at hw; omega
  have hb' : b ∈ Icc 0 (boundaryTop M : ℝ) := by
    by_cases h3 : M = 3
    · refine ⟨hb.1.1, ?_⟩
      simpa [boundaryTop, h3] using hb.2 h3
    · simpa [boundaryTop, h3] using hb.1
  refine paired_gain_signs ⟨hM, hYp, hY, profile_two_nonconstant hYp hYnc,
    hL.ordinary Y hYp hwY, hR.left_room,
    hb', hR.high, hL.geometric Y hYp hwY M hM hY, hη, ?_⟩
  rintro rfl _
  obtain ⟨gs, _, hB, he⟩ := exists_joinGaps hYp hY
  exact ⟨gs, he, hB, hgap rfl gs he hB⟩

/-- Assemble both paired orders, using the lighter assumptions for the individual arms. -/
theorem SplitFailure.false_of_paired_order {M k : ℕ} {b η : ℝ} {X H Y : Word}
    (hF : SplitFailure M b (H ++ M :: Y) k) (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hL : LighterHypotheses X) (hH : Bounded M H) (hY : Bounded M Y)
    (hHp : PositiveHost H) (hYp : PositiveHost Y) (hw : (H ++ M :: Y).sum ≤ X.sum)
    (hη : if M = 3 then η = 3/4 ∧ IsBinary Y else η = 1/2)
    (hgH : M = 3 → PaymentTernaryGaps H) (hgY : M = 3 → PaymentTernaryGaps Y) : False := by
  have hw' : (Y ++ M :: H).sum ≤ X.sum := by simp at hw ⊢; omega
  obtain ⟨hR, hR', hHnc, hYnc⟩ := hF.nonconstant_orders hM hb.1 hL hH hY hHp hYp hw
  have hHn : H ≠ [] := fun he => hHnc (he ▸ constantProfile_empty)
  have hYn : Y ≠ [] := fun he => hYnc (he ▸ constantProfile_empty)
  have hweights : 0 < η ∧ η < 1 ∧ PaymentWeight M η ∧ PaymentWeight M (1 - η) ∧
      (if M = 3 then (η = 3/4 ∧ IsBinary Y) ∨ η = 1/4 else η = 1/2) ∧
      (if M = 3 then (1 - η = 3/4 ∧ IsBinary H) ∨ 1 - η = 1/4 else 1 - η = 1/2) := by
    by_cases h3 : M = 3
    · obtain ⟨rfl, hbin⟩ : η = 3/4 ∧ IsBinary Y := by simpa [h3] using hη
      norm_num [PaymentWeight, h3, hbin]
    · have hhalf : η = 1/2 := by simpa [h3] using hη
      subst η
      norm_num [PaymentWeight, h3]
  obtain ⟨hη₀, hη₁, hweightY, hweightH, horderY, horderH⟩ := hweights
  exact paired_order_contradiction hM hb.1 hη₀ hη₁ hH hY
    (hHp.sum_pos hHn) (hYp.sum_pos hYn) (leftArmSigns_of_lighter hM hb.1 hL hH hHp hHn hw)
    (leftArmSigns_of_lighter hM hb.1 hL hY hYp hYn hw') hR hR'
    (armSigns_at_high hR hM hb hL hYp hY hYnc hw horderY hgY)
    (armSigns_at_high hR' hM hb hL hHp hH hHnc hw' horderH hgH)
    (hR.neighbour_payment hM hb hweightY hL hHp hH hHnc hYp hY hYn hw hgY)
    (hR'.neighbour_payment hM hb hweightH hL hYp hY hYnc hHp hH hHn hw' hgH)

private theorem SplitFailure.false_of_binary_right {b : ℝ} {k : ℕ} {X H Y : Word}
    (hF : SplitFailure 3 b (H ++ 3 :: Y) k) (hb : b ∈ Icc 0 1)
    (hL : LighterHypotheses X) (hH : Bounded 3 H) (hHp : PositiveHost H) (hY : IsBinary Y)
    (hYp : PositiveHost Y) (hw : (H ++ 3 :: Y).sum ≤ X.sum) : False := by
  have hY₃ : Bounded 3 Y := fun a ha => (hY.bounded a ha).trans (by decide)
  obtain ⟨hR, _, hHnc, hYnc⟩ :=
    hF.nonconstant_orders le_rfl hb hL hH hY₃ hHp hYp hw
  have hHn : H ≠ [] := fun he => hHnc (he ▸ constantProfile_empty)
  by_cases hlarge : 2/3 ≤ b
  · exact single_order_contradiction le_rfl hb hH hY₃ (hHp.sum_pos hHn)
      (leftArmSigns_of_lighter le_rfl hb hL hH hHp hHn hw) hR
      (single_gain_signs hY hR.left_room ⟨hlarge, hb.2⟩ hR.high)
  · exact hF.false_of_paired_order (η := 3/4) le_rfl ⟨hb, fun _ => le_of_not_ge hlarge⟩
      hL hH hY₃ hHp hYp hw ⟨rfl, hY⟩
      (fun _ => hF.paymentGaps_left hb hL hHn hY hw)
      (fun _ => hY.paymentGaps (profile_two_nonconstant hYp hYnc))

/-- Every failure at an actual maximum of at least three is impossible. -/
theorem SplitFailure.false_at_max {M k : ℕ} {b : ℝ} {X T : Word}
    (hF : SplitFailure M b T k) (hM : 3 ≤ M) (hb : b ∈ Icc 0 1)
    (hL : LighterHypotheses X) (hTp : PositiveHost T) (hT : Bounded M T)
    (hm : M ∈ T) (hw : T.sum ≤ X.sum) : False := by
  by_cases h3 : M = 3
  · subst M
    obtain ⟨gs, hne, hbin, he⟩ := exists_joinGaps hTp hT
    have hlen := two_le_length_of_three hbin (he.symm ▸ hm)
    obtain ⟨Y, hY⟩ := List.exists_mem_of_ne_nil gs hne
    obtain ⟨hs, _, hperm, hsum, hseries⟩ := expose_gap_at_end hY hlen hbin
    rw [he] at hsum hseries
    have hbin' : ∀ G ∈ hs, IsBinary G := fun G hG =>
      hbin G (hperm.symm.subset (List.mem_append.mpr (Or.inl hG)))
    exact (hF.transport hseries).false_of_binary_right hb hL (joinGaps_bounded hbin')
      (positive_of_joinGaps hbin') (hbin Y hY) ((hbin Y hY).positive) (hsum.symm.trans_le hw)
  · obtain ⟨H, Y, rfl⟩ := List.append_of_mem hm
    have hH : Bounded M H := fun a ha => hT a (List.mem_append.mpr (Or.inl ha))
    have hY : Bounded M Y := fun a ha =>
      hT a (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ha)))
    have hpH : PositiveHost H := fun a ha => hTp a (List.mem_append.mpr (Or.inl ha))
    have hpY : PositiveHost Y := fun a ha =>
      hTp a (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ha)))
    exact hF.false_of_paired_order (η := 1/2) hM ⟨hb, fun h => (h3 h).elim⟩ hL hH hY hpH hpY hw
      (by simp [h3]) (fun h => (h3 h).elim) (fun h => (h3 h).elim)

end Vatter
