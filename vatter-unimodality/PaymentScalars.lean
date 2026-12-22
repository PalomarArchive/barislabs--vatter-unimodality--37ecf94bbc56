module

public import PairInterface
public import FixedChecks
public import Mathlib.Tactic.IntervalCases

/-!
# The scalar inequalities for neighbouring charges

The sign certificates are pulled back to the actual pole. The variable
ordinary ratio is handled by concavity of the quadratic on [0,D].
-/

@[expose] public section


namespace Vatter

open Set VatterSigns

noncomputable section

/-- The two pole ranges in paired orders. -/
def PaymentPoleRange (M : ℕ) (b : ℝ) : Prop :=
  b ∈ Icc 0 1 ∧ (M = 3 → b ≤ 2/3)

/-- The neighbour comparison's resulting possible loss. -/
def paymentD (M : ℕ) (b : ℝ) : ℝ := paymentDeficit (decide (M=3)) b

/-- The uniform lower bound on the following right-arm coefficient. -/
def paymentL (M : ℕ) (b : ℝ) : ℝ := paymentNeighbour (decide (M=3)) b

theorem paymentL_eq (M : ℕ) (b : ℝ) : paymentL M b = 2-(1+paymentD M b)*(1+b) := rfl

theorem paymentD_three (b : ℝ) : paymentD 3 b = 1/2 + path b / 4 - b := by
  simp [paymentD, paymentDeficit]
  ring

theorem paymentD_larger {M : ℕ} (hM : M ≠ 3) (b : ℝ) :
    paymentD M b = pathRate b / 2 - b := by
  simp [paymentD, paymentDeficit, hM, pathRate]
  ring

private theorem paymentD_le_half_sub {M : ℕ} {b : ℝ} (hb : PaymentPoleRange M b) :
    paymentD M b ≤ 1/2 - 27*b/40 := by
  have ha := path_le_linear hb.1
  by_cases hM : M = 3
  · subst M
    rw [paymentD_three]
    linarith only [ha, hb.1.1]
  · rw [paymentD_larger hM, pathRate]
    linarith only [ha]

theorem paymentD_le_half {M : ℕ} {b : ℝ} (hb : PaymentPoleRange M b) :
    paymentD M b ≤ 1/2 := by linarith only [paymentD_le_half_sub hb, hb.1.1]

theorem paymentD_le_one_sub {M : ℕ} {b : ℝ} (hb : PaymentPoleRange M b) :
    paymentD M b ≤ 1-b := by linarith only [paymentD_le_half_sub hb, hb.1.2]

theorem payment_rate_bounds {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    1 ≤ pathRate b ∧ pathRate b ≤ 33/20 := by
  have h := pathRate_mono (by norm_num : (0:ℝ) ≤ 0) hb.1
  have h' := path_le_linear hb
  rw [pathRate_zero] at h
  exact ⟨h, by unfold pathRate; linarith only [h', hb.2]⟩

theorem payment_rate_three_le {b : ℝ} (hb : PaymentPoleRange 3 b) :
    pathRate b ≤ 184/135 := by
  have h := pathRate_mono hb.1.1 (hb.2 rfl)
  exact h.trans (by norm_num [pathRate, path])

private def paymentArgument (M : ℕ) (b : ℝ) : ℝ := if M=3 then 3*b/2 else b

private theorem paymentArgument_range {M : ℕ} {b : ℝ} (hb : PaymentPoleRange M b) :
    paymentArgument M b ∈ Icc 0 1 := by
  by_cases h : M=3
  · simp only [paymentArgument, h, ite_true]
    exact ⟨by linarith [hb.1.1], by linarith [hb.2 h]⟩
  · simpa [paymentArgument, h] using hb.1

private theorem payment_pole_argument (M : ℕ) (b : ℝ) :
    paymentPole (decide (M=3)) (paymentArgument M b) = b := by
  by_cases h : M=3 <;> simp [paymentPole, paymentArgument, h]

private theorem payment_sign_on_path {M : ℕ} {b : ℝ} (hb : PaymentPoleRange M b)
    (k : ℕ) (hk : k ≤ 8) :
    0 ≤ paymentSign (decide (M=3)) k (paymentArgument M b) := by
  by_cases hM : M=3
  · subst M
    let x := paymentArgument 3 b
    have hx : x ∈ Icc 0 1 := paymentArgument_range hb
    interval_cases k
    · exact payment_three_0 x hx.1 hx.2
    · exact payment_three_1 x hx.1 hx.2
    · exact payment_three_2 x hx.1 hx.2
    · exact payment_three_3 x hx.1 hx.2
    · exact payment_three_4 x hx.1 hx.2
    · exact payment_three_5 x hx.1 hx.2
    · exact payment_three_6 x hx.1 hx.2
    · exact payment_three_7 x hx.1 hx.2
    · exact payment_three_8 x hx.1 hx.2
  · simp only [hM, decide_false, paymentArgument, ite_false]
    interval_cases k
    · exact payment_larger_0 b hb.1.1 hb.1.2
    · exact payment_larger_1 b hb.1.1 hb.1.2
    · exact payment_larger_2 b hb.1.1 hb.1.2
    · exact payment_larger_3 b hb.1.1 hb.1.2
    · exact payment_larger_4 b hb.1.1 hb.1.2
    · exact payment_larger_5 b hb.1.1 hb.1.2
    · exact payment_larger_6 b hb.1.1 hb.1.2
    · exact payment_larger_7 b hb.1.1 hb.1.2
    · exact payment_larger_8 b hb.1.1 hb.1.2

/-- The checked inequalities at an actual pole. -/
structure PaymentScalarBounds (M : ℕ) (b : ℝ) : Prop where
  neighbour_nonneg : 0 ≤ paymentL M b
  neighbour_le_half : paymentL M b ≤ 1/2
  first_test : 1 ≤ 2*pathDelta b*(1-paymentD M b)
  start_test : paymentD M b * pathRate b ≤ paymentL M b*(2*pathDelta b*(1+b)-1)
  end_test : 1 ≤ 2*pathDelta b*(1+b-(1+2*b)*paymentD M b)
  slope_test : paymentD M b*(2*pathRate b-1) ≤ 1/2
  four_start : 4 ≤ pathDelta b*(5+3*b)
  four_first : paymentD M b*(4*pathRate b-1) ≤
    paymentL M b*(pathDelta b*(5+3*b)-4) + pathRate b
  four_later : paymentD M b*(4*pathRate b-1) ≤
    paymentL M b*(5*pathRate b-4) + pathRate b

theorem payment_scalar_bounds {M : ℕ} {b : ℝ} (hb : PaymentPoleRange M b) :
    PaymentScalarBounds M b := by
  have h0 := payment_sign_on_path hb 0 (by decide)
  have h1 := payment_sign_on_path hb 1 (by decide)
  have h2 := payment_sign_on_path hb 2 (by decide)
  have h3 := payment_sign_on_path hb 3 (by decide)
  have h4 := payment_sign_on_path hb 4 (by decide)
  have h5 := payment_sign_on_path hb 5 (by decide)
  have h6 := payment_sign_on_path hb 6 (by decide)
  have h7 := payment_sign_on_path hb 7 (by decide)
  have h8 := payment_sign_on_path hb 8 (by decide)
  simp only [paymentSign, payment_pole_argument] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, sub_nonneg.mp h1, sub_nonneg.mp h2, sub_nonneg.mp h3, sub_nonneg.mp h4,
    sub_nonneg.mp h5, sub_nonneg.mp h6, sub_nonneg.mp h7, sub_nonneg.mp h8⟩

/-- The six four-tuples for an exception one rank earlier than the active fall. -/
inductive PaymentEarlierRow : ℕ → ℕ → ℕ → ℕ → Prop
  | twoThree : PaymentEarlierRow 2 3 1 0
  | threeThree : PaymentEarlierRow 3 3 1 0
  | fiveFour : PaymentEarlierRow 5 4 1 0
  | fiveEight : PaymentEarlierRow 5 8 5 1
  | thirteen : PaymentEarlierRow 13 13 6 1
  | twentyOne : PaymentEarlierRow 21 18 7 1

private theorem payment_fall_on_path {M : ℕ} {b : ℝ} (hb : PaymentPoleRange M b)
    {A B C E : ℕ} (h : PaymentEarlierRow A B C E) :
    0 ≤ paymentFall (decide (M=3)) A B C E (paymentArgument M b) := by
  by_cases hM : M=3
  · subst M
    let x := paymentArgument 3 b
    have hx : x ∈ Icc 0 1 := paymentArgument_range hb
    cases h
    · exact payment_three_2_3_1_0 x hx.1 hx.2
    · exact payment_three_3_3_1_0 x hx.1 hx.2
    · exact payment_three_5_4_1_0 x hx.1 hx.2
    · exact payment_three_5_8_5_1 x hx.1 hx.2
    · exact payment_three_13_13_6_1 x hx.1 hx.2
    · exact payment_three_21_18_7_1 x hx.1 hx.2
  · simp only [hM, decide_false, paymentArgument, ite_false]
    cases h
    · exact payment_larger_2_3_1_0 b hb.1.1 hb.1.2
    · exact payment_larger_3_3_1_0 b hb.1.1 hb.1.2
    · exact payment_larger_5_4_1_0 b hb.1.1 hb.1.2
    · exact payment_larger_5_8_5_1 b hb.1.1 hb.1.2
    · exact payment_larger_13_13_6_1 b hb.1.1 hb.1.2
    · exact payment_larger_21_18_7_1 b hb.1.1 hb.1.2

theorem payment_earlier_poly {M : ℕ} {b : ℝ} (hb : PaymentPoleRange M b)
    {A B C E : ℕ} (h : PaymentEarlierRow A B C E) :
    paymentD M b*(pathRate b*C-E) ≤
      paymentL M b*(pathDelta b*(B+b*A)-C)+pathRate b*E := by
  have hh := payment_fall_on_path hb h
  simp only [paymentFall, payment_pole_argument] at hh
  exact sub_nonneg.mp hh

/-- The two endpoint checks imply the quadratic bound in the low ratio range. -/
theorem payment_small_ratio_poly {M : ℕ} {b y : ℝ} (hb : PaymentPoleRange M b)
    (hy : 0 ≤ y) (hD : y ≤ paymentD M b) :
    0 ≤ (y-paymentD M b)*(pathRate b-y) +
      paymentL M b*(2*pathDelta b*(1+b-(1+2*b)*y)-1) := by
  let D := paymentD M b
  let L := paymentL M b
  let t := pathRate b
  let d := pathDelta b
  let f : ℝ → ℝ := fun x => (x-D)*(t-x)+L*(2*d*(1+b-(1+2*b)*x)-1)
  change 0 ≤ f y
  have h := payment_scalar_bounds hb
  have h0 : 0 ≤ f 0 := by
    dsimp [f, D, L, t, d]
    linarith only [h.start_test]
  have h1 : 0 ≤ f D := by
    dsimp [f, D, L, t, d]
    rw [sub_self, zero_mul, zero_add]
    exact mul_nonneg h.neighbour_nonneg (sub_nonneg.mpr h.end_test)
  obtain hdz | hdp := (show 0 ≤ D from hy.trans hD).eq_or_lt
  · rwa [le_antisymm (hD.trans hdz.ge) hy]
  have hh : D*f y = (D-y)*f 0 + y*f D + D*y*(D-y) := by
    dsimp [f]
    ring
  apply nonneg_of_mul_nonneg_right _ hdp
  rw [hh]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hD) h0) (mul_nonneg hy h1))
    (mul_nonneg (mul_nonneg hdp.le hy) (sub_nonneg.mpr hD))

end

end Vatter
