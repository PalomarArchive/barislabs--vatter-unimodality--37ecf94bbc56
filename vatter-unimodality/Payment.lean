module

public import PaymentLeft
public import FailureReduction

/-! Section 9, the three neighbouring terms at the actual rectangle and witness. -/

@[expose] public section


namespace Vatter

open Finset

noncomputable section

private theorem payment_interval_two (M : ℕ) :
    Icc M (M+1) = {M,M+1} := by
  ext j
  simp only [mem_Icc, mem_insert, mem_singleton]
  omega

private theorem payment_interval_three (M : ℕ) :
    Icc M (M+2) = {M,M+1,M+2} := by
  ext j
  simp only [mem_Icc, mem_insert, mem_singleton]
  omega

/-- Lemma 5.2 at the actual cut, with the witness rate attached to that cut. -/
theorem neighbour_payment {M n v : ℕ} {b η : ℝ} {H Y : Word}
    (hM : 3 ≤ M) (hb : PaymentPoleRange M b) (hweight : PaymentWeight M η)
    (hH : PositiveHost H) (hconst : ¬ ConstantProfile H) (hO : OrdinaryCondition H)
    (hG : PaymentGeometry M H) (hY : Bounded M Y) (hYpos : PositiveHost Y) (hYne : Y ≠ [])
    (hGY : PaymentGeometry M Y) (hg : M=3 → PaymentTernaryGaps Y)
    (hl : pathRate b ≤ witnessRate M Y v) (hn : n=pathCut M b H+v+1)
    (hcut : pathCut M b Y+M+1 < n) :
    NeighbourPayment M b η (witnessRate M Y v) H Y n v := by
  intro he hv
  let i := n-(M+1)
  let Z := pathCharge M b H
  let T := pairedArmTerm M b η (witnessRate M Y v) Y
  have heq : i = n-(M+1) := rfl
  have hq : M+1 ≤ pathCut M b Y := he.2.1
  have hp : pathCut M b H < i := by omega
  have hi : 5 ≤ i := by omega
  have hpost := path_smoothedPost (by omega : 2 ≤ M) hG hb.1
  have hZ := pathCharge_nonneg hM hb.1 hpost
  have ⟨h₁,h₂,h₃⟩ :=
    payment_right hM hb hweight hY hYpos hYne hGY hg hl hv he
  change T M=1 at h₁
  change -paymentD M b ≤ T (M+1) at h₂
  change M+2 ≤ v → paymentL M b ≤ T (M+2) at h₃
  have hmid := mul_le_mul_of_nonneg_left h₂ (hZ i)
  have hL := (payment_scalar_bounds hb).neighbour_nonneg
  have hpay : PaymentLeftBound M b H i := by
    by_cases hD : 0 < paymentD M b
    · exact payment_left hM hb hH hconst hO hG hi hp hD
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hD) (hZ i)).trans
        (add_nonneg (hZ (i+1)) (mul_nonneg hL (hZ (i-1))))
  change paymentD M b*Z i ≤ Z (i+1)+paymentL M b*Z (i-1) at hpay
  change 0 ≤ ∑ j ∈ Icc M (min (M+2) v), Z (n-j)*T j
  have e₁ : n-M=i+1 := by omega
  have e₂ : n-(M+2)=i-1 := by omega
  by_cases hu : v=M+1
  · rw [show min (M+2) v=M+1 by omega, payment_interval_two, sum_pair (by omega),
      e₁,h₁,mul_one,← heq]
    have hz : Z (i-1)=0 := charge_zero_through (by omega)
    rw [hz,mul_zero,add_zero] at hpay
    linarith only [hmid,hpay]
  · have hv' : M+2 ≤ v := by omega
    rw [min_eq_left hv', payment_interval_three, sum_insert (by simp), sum_insert (by simp),
      sum_singleton, e₁, e₂, h₁, mul_one, ← heq]
    have hlast := mul_le_mul_of_nonneg_left (h₃ hv') (hZ (i-1))
    linarith only [hpay,hmid,hlast]

/-- The same payment at a high rectangle using the joint lighter-host hypotheses. -/
theorem HighRectangle.neighbour_payment {M k : ℕ} {b η : ℝ} {X H Y : Word}
    (hR : HighRectangle M b H Y k) (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hη : PaymentWeight M η) (hL : LighterHypotheses X)
    (hHp : PositiveHost H) (hH : Bounded M H) (hconst : ¬ ConstantProfile H)
    (hYp : PositiveHost Y) (hY : Bounded M Y) (hYne : Y ≠ [])
    (hw : (H ++ M :: Y).sum ≤ X.sum) (hg : M=3 → PaymentTernaryGaps Y) :
    NeighbourPayment M b η (witnessRate M Y (k-pathCut M b H)) H Y
      (k+1) (k-pathCut M b H) := by
  simp only [List.sum_append, List.sum_cons] at hw
  have hwH : H.sum < X.sum := by omega
  have hwY : Y.sum < X.sum := by omega
  exact Vatter.neighbour_payment hM hb hη hHp hconst (hL.ordinary H hHp hwH)
    (hL.geometric H hHp hwH M hM hH) hY hYp hYne (hL.geometric Y hYp hwY M hM hY)
    hg hR.high.le (by have := hR.left_room; omega) (by have := hR.right_room; omega)

end

end Vatter
