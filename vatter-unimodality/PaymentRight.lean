module

public import PaymentScalars
public import HighCoefficients
public import TernaryFirst
public import BinaryArmRate

/-! The three right-arm coefficients at the exceptional gain. -/

@[expose] public section


namespace Vatter

open PowerSeries Set VatterSigns VatterHigh VatterTernary

noncomputable section

/-- Path order on an arm throughout the pole interval. -/
def PaymentGeometry (M : ℕ) (H : Word) : Prop :=
  ∀ b ∈ Icc (0 : ℝ) 1, SmoothedOrder b (pathRate b) (pathCorrection M b) (some H)

/-- The allowed paired weights, oriented by the right arm. -/
def PaymentWeight (M : ℕ) (η : ℝ) : Prop :=
  if M=3 then η=1/4 ∨ η=3/4 else η=1/2

/-- At ceiling three every gap of the arm has two rank-two words. -/
def PaymentTernaryGaps (Y : Word) : Prop :=
  ∀ gs : List Word, joinGaps gs = Y → (∀ H ∈ gs, IsBinary H) →
    ∀ H ∈ gs, profile (some H) 2 = 2

theorem exception_three_binary {b : ℝ} {Y : Word} (hp : PositiveHost Y) (hY : Bounded 3 Y)
    (hg : PaymentTernaryGaps Y) (he : GainException 3 b Y 4) : IsBinary Y := by
  have hno : 3 ∉ Y := by
    intro h3
    obtain ⟨gs, hne, hbin, heq⟩ := exists_joinGaps hp hY
    have hl := two_le_length_of_three hbin (heq.symm ▸ h3)
    have hh := (joinGain_start hl hbin (hg gs heq hbin)).zero 3 (by omega)
    change coeff 3 (gain 3 (joinGaps gs)) = 0 at hh
    rw [heq, he.2.2.2.1] at hh
    norm_num at hh
  intro a ha
  have h₁ := hp a ha
  have h₂ := hY a ha
  have h₃ : a ≠ 3 := by rintro rfl; exact hno ha
  omega

private theorem payment_rate_cap {M v : ℕ} {Y : Word} (hv : M < v) :
    witnessRate M Y v ≤ 2 :=
  (witnessRate_le_cumulativeRatio hv (by omega) Y).trans (realRatio_le_two Y _)

private theorem exceptional_three_cap {b : ℝ} {Y : Word} {v : ℕ}
    (hp : PositiveHost Y) (hY : Bounded 3 Y) (hg : PaymentTernaryGaps Y)
    (he : GainException 3 b Y 4) (hv : 4 ≤ v) : witnessRate 3 Y v ≤ 5/3 :=
  VatterBinaryArm.binary_witness_cap_four (exception_three_binary hp hY hg he) hv

private theorem paired_rate_cost {M : ℕ} {b η l : ℝ} (hweight : PaymentWeight M η)
    (hl : pathRate b ≤ l) (hc : l ≤ 2) (hc3 : M=3 → l ≤ 5/3) :
    pairedArmRate b η l - b ≤ 1+paymentD M b := by
  by_cases hM : M=3
  · subst M
    change η=1/4 ∨ η=3/4 at hweight
    have hh := hc3 rfl
    obtain rfl | rfl := hweight
    all_goals rw [pairedArmRate, paymentD_three, pathRate] at *
    all_goals linarith only [hl, hh]
  · have he : η=1/2 := by simpa [PaymentWeight, hM] using hweight
    subst η
    rw [pairedArmRate, paymentD_larger hM]
    linarith only [hc]

private theorem gainRank_cum (M : ℕ) (Y : Word) (n : ℕ) :
    gainRank M Y (n+1) = 2*realCum Y n-realCum Y (n+1) -
      if M ≤ n then realCum Y (n-M) else 0 := by
  rw [gainRank_succ, sub_mul, realRatio_mul]

private theorem exception_lower_realCum {M : ℕ} {b : ℝ} {Y : Word}
    (he : GainException M b Y (M+1)) (i : ℕ) (hi : i<M) :
    realCum Y i = (2:ℝ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
      have h := gainRank_cum M Y i
      rw [ite_eq_right (by omega : ¬ M ≤ i), sub_zero, ih (by omega), ← pow_succ'] at h
      change coeff (i+1) (gain M Y) = _ at h
      rw [he.2.2.1 _ hi] at h
      linarith only [h]

private theorem exceptional_right_data {M : ℕ} {b : ℝ} {Y : Word} (hM : 3 ≤ M)
    (he : GainException M b Y (M+1)) :
    let N : ℝ := 2^(M-1)
    realCum Y (M-1) = N ∧ realCum Y M = 2*N-1 ∧
      profile (some Y) M = N-1 ∧ profile (some Y) (M+1) = 2*N-3 ∧
      realCum Y (M+1) = 4*N-4 := by
  dsimp only
  have h₀ := exception_lower_realCum he (M-1) (by omega)
  have h₁ := early_gain_formula (by omega : 0<M) le_rfl Y
  have hc := realRatio_mul Y (M-1)
  rw [show M-1+1 = M by omega] at hc
  rw [he.2.2.2.1, sub_mul, hc, h₀] at h₁
  have h₁' : realCum Y M = 2*(2:ℝ)^(M-1)-1 := by linarith only [h₁]
  have h₂ := gainRank_cum M Y M
  change coeff (M+1) (gain M Y) = _ at h₂
  rw [he.2.2.2.2, ite_eq_left le_rfl, Nat.sub_self, realCum_zero, h₁'] at h₂
  have h₃ := realCum_succ Y (M-1)
  have h₄ := realCum_succ Y M
  rw [show M-1+1 = M by omega, h₀, h₁'] at h₃
  rw [h₁'] at h₄
  exact ⟨h₀, h₁', by linarith only [h₃], by linarith only [h₂,h₄], by linarith only [h₂]⟩

private theorem payment_pow_at_least_four (M : ℕ) (hM : 3 ≤ M) :
    (4:ℝ) ≤ (2:ℝ)^(M-1) := by
  calc
    (4:ℝ) = (2:ℝ)^2 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem payment_pow_at_least_eight (M : ℕ) (hM : 4 ≤ M) :
    (8:ℝ) ≤ (2:ℝ)^(M-1) := by
  calc
    (8:ℝ) = (2:ℝ)^3 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem exception_right_gain_two {M : ℕ} {b : ℝ} {Y : Word} (hM : 3 ≤ M)
    (hY : Bounded M Y) (hYpos : 0 < Y.sum) (he : GainException M b Y (M+1)) :
    2 ≤ coeff (M+2) (gain M Y) := by
  obtain ⟨_, hcm, _, _, hcm1⟩ := exceptional_right_data hM he
  have hcm0 := realCum_pos Y M
  have hratio : (3:ℝ)/2 < realRatio Y M := by
    have hh := realRatio_mul Y M
    apply lt_of_mul_lt_mul_right _ hcm0.le
    rw [hh, hcm, hcm1]
    linarith only [payment_pow_at_least_four M hM]
  have hc1 : realCum Y 1 = 2 := by norm_num [realCum_succ Y 0, profile_one hYpos]
  have h := rawGain M Y 0
  simp only [zero_add, realCum_zero, mul_one, hc1] at h
  change realRatio Y M * coeff (M+1) (gain M Y) + realRatio Y M - 2 ≤ _ at h
  rw [he.2.2.2.2, mul_one] at h
  have hstrict : 1 < coeff (M+2) (gain M Y) := by linarith only [h, hratio]
  obtain ⟨z, hz⟩ := gainRank_integral hY (M+2)
  change coeff (M+2) (gain M Y) = (z:ℝ) at hz
  rw [hz] at hstrict ⊢
  exact_mod_cast (show (2:ℤ) ≤ z by
    have hh : (1:ℤ) < z := by exact_mod_cast hstrict
    omega)

private theorem exception_right_gain_solo {M : ℕ} {b : ℝ} {Y : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) (hY : Bounded M Y) (hYpos : 0 < Y.sum)
    (hG : PaymentGeometry M Y) (he : GainException M b Y (M+1))
    (hq : pathCut M b Y < M+2) :
    (if M=3 then (4:ℝ) else 5) ≤ coeff (M+2) (gain M Y) := by
  have hpost := path_smoothedPost (by omega : 2 ≤ M) hG hb.1
  have hr := ordinary_step_after_pathCut hM hb.1 hpost (by omega : 3 ≤ M+2) hq
  rw [show M+2-1=M+1 by omega] at hr
  obtain ⟨_, _, _, hf, hc⟩ := exceptional_right_data hM he
  have hc1 : realCum Y 1 = 2 := by norm_num [realCum_succ Y 0, profile_one hYpos]
  have hP := gainRank_cum M Y (M+1)
  rw [ite_eq_left (by omega : M ≤ M+1), show M+1-M=1 by omega, hc1, realCum_succ Y (M+1),
    hc] at hP
  have hraw : (2-pathRate b)*(2*(2:ℝ)^(M-1)-3) ≤ coeff (M+2) (gain M Y) := by
    rw [hf] at hr
    change coeff (M+2) (gain M Y) = _ at hP
    nlinarith only [hP,hr]
  obtain ⟨z, hz⟩ := gainRank_integral hY (M+2)
  change coeff (M+2) (gain M Y) = (z:ℝ) at hz
  rw [hz] at hraw ⊢
  by_cases heM : M=3
  · subst M
    norm_num at hraw ⊢
    have hstrict : (3:ℝ) < z := by linarith only [hraw, payment_rate_three_le hb]
    exact_mod_cast (show (4:ℤ) ≤ z by
      have hh : (3:ℤ) < z := by exact_mod_cast hstrict
      omega)
  · rw [ite_eq_right heM]
    have hn := payment_pow_at_least_eight M (by omega)
    have ht := (payment_rate_bounds hb.1).2
    have hc' : (91:ℝ)/20 ≤ (2-pathRate b)*(2*(2:ℝ)^(M-1)-3) := by
      have hh := mul_le_mul (show (7:ℝ)/20 ≤ 2-pathRate b by linarith only [ht])
        (show (13:ℝ) ≤ 2*(2:ℝ)^(M-1)-3 by linarith only [hn])
        (by norm_num) (by linarith only [ht])
      linarith only [hh]
    have hstrict : (4:ℝ) < z := by linarith only [hc', hraw]
    exact_mod_cast (show (5:ℤ) ≤ z by
      have hh : (4:ℤ) < z := by exact_mod_cast hstrict
      omega)

private theorem geom_gain_payment_step (M : ℕ) (b : ℝ) (Y : Word) (n : ℕ) :
    coeff (n+1) (geomSeries b * gain M Y) =
      coeff (n+1) (gain M Y) + b*coeff n (geomSeries b * gain M Y) := by
  have h : tiltFactor b*(geomSeries b*gain M Y) = gain M Y := by
    rw [← mul_assoc, tilt_geomSeries, one_mul]
  have hc := congrArg (coeff (R := ℝ) (n+1)) h
  rw [coeff_tilt_succ] at hc
  exact sub_eq_iff_eq_add.mp hc

private theorem geom_exception_lower {M : ℕ} {b : ℝ} {Y : Word}
    (he : GainException M b Y (M+1)) (i : ℕ) (hi : i<M) :
    coeff i (geomSeries b*gain M Y) = 0 := by
  rw [mul_comm, coeff_mul_range]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [he.2.2.1 j (by omega), zero_mul]

private theorem appliedGain_exception_coeffs {M : ℕ} {b : ℝ} {Y : Word} (hM : 1≤M)
    (he : GainException M b Y (M+1)) (l : ℝ) :
    appliedGainCoeff M b l Y M = 1 ∧
      appliedGainCoeff M b l Y (M+1) = 1+b-l ∧
      appliedGainCoeff M b l Y (M+2) = coeff (M+2) (gain M Y)-(l-b)*(1+b) := by
  have h := geom_exception_lower he (M-1) (by omega)
  have hstep := geom_gain_payment_step M b Y (M-1)
  rw [show M-1+1=M by omega, h, he.2.2.2.1, mul_zero, add_zero] at hstep
  have hx := geom_gain_payment_step M b Y M
  rw [he.2.2.2.2, hstep, mul_one] at hx
  have hxx := geom_gain_payment_step M b Y (M+1)
  rw [hx] at hxx
  have hM' := appliedGainCoeff_succ M b l Y (M-1)
  rw [show M-1+1=M by omega, h, hstep, mul_zero, sub_zero] at hM'
  refine ⟨hM', ?_, ?_⟩
  · rw [appliedGainCoeff_succ, hx, hstep, mul_one]
  · rw [appliedGainCoeff_succ, hxx, hx]
    ring

/-- The three right-hand bounds, with the third needed only inside the sum. -/
theorem payment_right {M v : ℕ} {b η : ℝ} {Y : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) (hweight : PaymentWeight M η) (hY : Bounded M Y)
    (hp : PositiveHost Y) (hYne : Y ≠ []) (hG : PaymentGeometry M Y)
    (hg : M=3 → PaymentTernaryGaps Y)
    (hl : pathRate b ≤ witnessRate M Y v) (hv : M+1 ≤ v)
    (he : GainException M b Y (M+1)) :
    let T := pairedArmTerm M b η (witnessRate M Y v) Y
    T M = 1 ∧ -paymentD M b ≤ T (M+1) ∧ (M+2 ≤ v → paymentL M b ≤ T (M+2)) := by
  let l := witnessRate M Y v
  let R := pairedArmRate b η l
  have hc : l ≤ 2 := payment_rate_cap (by omega)
  have hc3 (h : M=3) : l ≤ 5/3 := by
    subst M
    exact exceptional_three_cap hp hY (hg rfl) he (by omega)
  have hR := paired_rate_cost hweight hl hc hc3
  have hq : M+1 ≤ pathCut M b Y := he.2.1
  have hRcoeff := appliedGain_exception_coeffs (by omega : 1≤M) he R
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [pairedArmTerm, ite_eq_left (by omega), hRcoeff.1]
  · rw [pairedArmTerm, ite_eq_left hq, hRcoeff.2.1]
    linarith only [hR]
  · intro hvg
    unfold pairedArmTerm
    split_ifs with hpair
    · rw [hRcoeff.2.2, paymentL_eq]
      exact sub_le_sub (exception_right_gain_two hM hY (hp.sum_pos hYne) he)
        (mul_le_mul_of_nonneg_right hR (by linarith only [hb.1.1]))
    · have hgain := exception_right_gain_solo hM hb hY (hp.sum_pos hYne) hG he (by omega)
      rw [(appliedGain_exception_coeffs (by omega : 1≤M) he l).2.2]
      have hL := (payment_scalar_bounds hb).neighbour_le_half
      by_cases hM3 : M=3
      · have hη : (1:ℝ)/4 ≤ η := by
          have hh : η=1/4 ∨ η=3/4 := by simpa [PaymentWeight,hM3] using hweight
          rcases hh with rfl | rfl <;> norm_num
        have hcost : (l-b)*(1+b) ≤ (16:ℝ)/9 := by
          have hh := mul_le_mul_of_nonneg_right (sub_le_sub_right (hc3 hM3) b)
            (by linarith only [hb.1.1] : 0 ≤ 1+b)
          nlinarith only [hh, sq_nonneg (b-1/3)]
        rw [ite_eq_left hM3] at hgain
        have hprofit : (20:ℝ)/9 ≤ coeff (M+2) (gain M Y)-(l-b)*(1+b) := by
          linarith only [hgain,hcost]
        exact hL.trans ((by norm_num : (1:ℝ)/2 ≤ 1/4*(20/9)).trans
          (mul_le_mul hη hprofit (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/4).trans hη)))
      · have hh : η=1/2 := by simpa [PaymentWeight,hM3] using hweight
        subst η
        have hcost : (l-b)*(1+b) ≤ (9:ℝ)/4 := by
          have hh := mul_le_mul_of_nonneg_right (sub_le_sub_right hc b)
            (by linarith only [hb.1.1] : 0 ≤ 1+b)
          nlinarith only [hh, sq_nonneg (b-1/2)]
        rw [ite_eq_right hM3] at hgain
        exact hL.trans (by linarith only [hgain,hcost])

end

end Vatter
