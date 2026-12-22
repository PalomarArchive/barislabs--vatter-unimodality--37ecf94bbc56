module

public import PaymentCharges
public import FallRows

/-! Payment of the middle loss, including the two possible Appendix B exceptions. -/

@[expose] public section


namespace Vatter

noncomputable section

variable {M i : ℕ} {b : ℝ} {H : Word}

local notation "f" => profile (some H)
local notation "Z" => pathCharge M b H
local notation "p" => pathCut M b H
local notation "D" => paymentD M b
local notation "L" => paymentL M b
local notation "t" => pathRate b
local notation "δ" => pathDelta b
local notation "y" => ordinaryRatio H i

private theorem fall_at_previous (hi : 5 ≤ i) (h : FallInequality H (i-1)) :
    2*(1-y)*f (i-1) ≤ f (i-2) := by
  have he := ordinaryRatio_mul_prev H (show 0 < i by omega)
  change 2*(f (i-1) - f (i-1+1)) ≤ f (i-1-1) at h
  rw [show i-1+1=i by omega, show i-1-1=i-2 by omega] at h
  linarith only [h,he]

private theorem left_fall_first_excluded (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hi : 5 ≤ i) (he : i=p+1) (hs : y<D) (hpos : 0 < f (i-1))
    (hf : 2*(1-y)*f (i-1) ≤ f (i-2)) : False := by
  have hstart := (payment_scalar_bounds hb).first_test
  have hδ : 0 < δ := by linarith only [(pathDelta_bounds hb.1).1]
  have hlt : 1 < 2*δ*(1-y) := by
    exact hstart.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_left hs 1) (by positivity))
  have hmul := mul_lt_mul_of_pos_right hlt hpos
  have hf' := mul_le_mul_of_nonneg_left hf hδ.le
  have hp := charge_cut_head hM hb hi he
  linarith only [hmul, hp,
    show δ*(2*(1-y)*f (i-1)) = (2*δ*(1-y))*f (i-1) by ring, hf']

private theorem left_fall_lower (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hi : 5 ≤ i) (hp : p+2 ≤ i) (hy : 0 ≤ y)
    (hprev : 2*(1-y)*f (i-1) ≤ f (i-2))
    (hfall : i=p+2 → FallInequality H (i-2)) :
    (2*δ*(1+b-(1+2*b)*y)-1)*f (i-1) ≤ Z (i-1) := by
  by_cases he : i=p+2
  · have h := hfall he
    change 2*(f (i-2)-f (i-2+1)) ≤ f (i-2-1) at h
    rw [show i-2+1=i-1 by omega, show i-2-1=i-3 by omega] at h
    have hstep := (mul_le_mul_of_nonneg_left (sub_le_sub_right hprev _) (by norm_num)).trans h
    have hsum : (2*(1+b-(1+2*b)*y))*f (i-1) ≤ f (i-2)+b*f (i-3) := by
      calc
        _ = 2*(1-y)*f (i-1) + b*(2*(2*(1-y)*f (i-1)-f (i-1))) := by ring
        _ ≤ _ := add_le_add hprev (mul_le_mul_of_nonneg_left hstep hb.1.1)
    have hm := mul_le_mul_of_nonneg_left hsum (by linarith only [(pathDelta_bounds hb.1).1] :
      0 ≤ δ)
    have hcharge := charge_first_lower hM hb hi he
    calc
      _ = δ*(2*(1+b-(1+2*b)*y)*f (i-1))-f (i-1) := by ring
      _ ≤ _ := (sub_le_sub_right hm _).trans hcharge
  · rw [show i-1=i-2+1 by omega, pathCharge_after (by omega : p < i-2),
      show i-2+1=i-1 by omega]
    have hδ := pathDelta_bounds hb.1
    have ht := (payment_rate_bounds hb.1).1
    have hcompare : δ*(1+b-(1+2*b)*y) ≤ t*(1-y) := by
      have hh := mul_nonneg hb.1.1 (sub_nonneg.mpr hδ.2)
      have hh' := mul_nonneg (mul_nonneg hb.1.1 (by linarith only [hδ.1] : 0 ≤ 2*δ-1)) hy
      have heq : t = δ+b := by rw [pathDelta]; ring
      calc
        _ ≤ δ*(1+b-(1+2*b)*y) + (b*(1-δ)+b*(2*δ-1)*y) :=
          le_add_of_nonneg_right (add_nonneg hh hh')
        _ = _ := by rw [heq]; ring
    have hmul := mul_le_mul_of_nonneg_right hcompare (profile_nonneg H (i-1))
    have ht' := mul_le_mul_of_nonneg_left hprev (by linarith only [ht] : 0 ≤ t)
    linarith only [hmul, ht']

private theorem left_fall_generic (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hi : 5 ≤ i) (hp : p < i) (hy : 0 ≤ y) (hs : y<D)
    (hpos : 0 < f (i-1)) (hnext : y*Z i ≤ Z (i+1))
    (hfirst : FallInequality H (i-1)) (hsecond : i=p+2 → FallInequality H (i-2)) :
    PaymentLeftBound M b H i := by
  have hf := fall_at_previous hi hfirst
  have hp' : p+2 ≤ i := by
    by_contra! hh
    exact left_fall_first_excluded hM hb hi (by omega) hs hpos hf
  have hlow := left_fall_lower hM hb hi hp' hy hf hsecond
  have hu := charge_ordinary_upper hb hp (by omega)
  have he := ordinaryRatio_mul_prev H (show 0 < i by omega)
  have hu' : Z i ≤ (t-y)*f (i-1) := by linarith only [hu,he]
  have hh := mul_le_mul_of_nonpos_left hu' (sub_nonpos.mpr hs.le)
  have hL := (payment_scalar_bounds hb).neighbour_nonneg
  have hh' := mul_le_mul_of_nonneg_left hlow hL
  have hpoly := mul_nonneg (payment_small_ratio_poly hb hy hs.le) hpos.le
  unfold PaymentLeftBound
  linarith only [hnext,hh,hh',hpoly,
    show L*((2*δ*(1+b-(1+2*b)*y)-1)*f (i-1)) =
      (L*(2*δ*(1+b-(1+2*b)*y)-1))*f (i-1) by ring]

private theorem left_fall_simple (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hG : PaymentGeometry M H) (hi : 5 ≤ i) (hp : p < i) (hD : 0 < D)
    (hy : y≤1/2) (h : (f (i-1)-f i)/2 ≤ f i-f (i+1)) :
    PaymentLeftBound M b H i := by
  have ht := (payment_rate_bounds hb.1).1
  have hf : t-y ≤ (2*t-1)*(1-y) := by
    have hh := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1-2*y by linarith only [hy])
    linarith only [hh]
  have hD' : D*(t-y) ≤ (1-y)/2 := by
    have hh := mul_le_mul_of_nonneg_left hf hD.le
    have hh' := mul_le_mul_of_nonneg_right (payment_scalar_bounds hb).slope_test
      (show 0 ≤ 1-y by linarith only [hy])
    linarith only [hh,hh']
  have hu := charge_ordinary_upper hb hp (by omega)
  have he := ordinaryRatio_mul_prev H (show 0 < i by omega)
  have hu' : Z i ≤ (t-y)*f (i-1) := by linarith only [hu,he]
  have hpost := path_smoothedPost (by omega : 2 ≤ M) hG hb.1
  have hL := (payment_scalar_bounds hb).neighbour_nonneg
  have hprev : 0 ≤ L*Z (i-1) := mul_nonneg hL (pathCharge_nonneg hM hb.1 hpost _)
  unfold PaymentLeftBound
  calc
    _ ≤ D*((t-y)*f (i-1)) := mul_le_mul_of_nonneg_left hu' hD.le
    _ ≤ ((1-y)/2)*f (i-1) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD' (profile_nonneg H _)
    _ ≤ f i-f (i+1) := by linarith only [h,he]
    _ ≤ Z (i+1) := by
      rw [pathCharge_after hp]
      have ht' := mul_le_mul_of_nonneg_right ht (profile_nonneg H i)
      linarith only [ht']
    _ ≤ _ := le_add_of_nonneg_right hprev

private theorem left_fall_four (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hi : 5 ≤ i) (hp : p < i) (hD : 0 < D)
    (h₁ : f (i-3)=3) (h₂ : f (i-2)=5) (h₃ : f (i-1)=4) (h₄ : f i=1)
    (h₅ : f (i+1)=0) : PaymentLeftBound M b H i := by
  have htests := payment_scalar_bounds hb
  have hu := charge_ordinary_upper hb hp (by omega)
  rw [h₃,h₄] at hu
  have hn := pathCharge_after hp
  rw [h₄,h₅,mul_one,sub_zero] at hn
  have hstart : p+2 ≤ i := by
    by_contra! hh
    have h := charge_cut_two hM hb hi (show i=p+1 by omega)
    rw [h₁,h₂,h₃] at h
    linarith only [h,htests.four_start]
  have hcenter := mul_le_mul_of_nonneg_left hu hD.le
  unfold PaymentLeftBound
  rw [hn]
  by_cases he : i=p+2
  · have h := charge_first_lower hM hb hi he
    rw [h₁,h₂,h₃] at h
    have hh := mul_le_mul_of_nonneg_left h htests.neighbour_nonneg
    linarith only [hh, hcenter, htests.four_first]
  · have h := pathCharge_after (show p < i-2 by omega)
    rw [show i-2+1=i-1 by omega,h₂,h₃] at h
    rw [h]
    linarith only [hcenter,htests.four_later]

private theorem previous_exception (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hG : PaymentGeometry M H) (hi : 5 ≤ i) (hp : p < i) (hD : 0 < D)
    (hy : y<1/2) (he : FallException H (i-1)) : PaymentLeftBound M b H i := by
  obtain ⟨row,hr⟩ := he
  have hf := hr.four_counts
  rw [show i-1-1=i-2 by omega, show i-1+1=i by omega, show i-1+2=i+1 by omega] at hf
  have hpos := hr.2
  rw [hr.1.weight] at hpos
  cases row
  case zeroOne | oneOne =>
    exfalso
    simp only [FallRow.offset, FallRow.weight] at hpos
    omega
  case zeroOneOne =>
    have h₁ := hr.row_four_previous
    rw [show i-1-2=i-3 by omega] at h₁
    simp only [FallRow.four,Prod.mk.injEq] at hf
    exact left_fall_four hM hb hi hp hD h₁ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
  case oneOneOne =>
    exfalso
    simp only [FallRow.four,Prod.mk.injEq] at hf
    have h := ordinaryRatio_mul_prev H (show 0 < i by omega)
    rw [hf.2.1,hf.2.2.1] at h
    linarith only [h,hy]
  all_goals
    apply left_fall_simple hM hb hG hi hp hD hy.le
    simp only [FallRow.four,Prod.mk.injEq] at hf
    rw [hf.2.1,hf.2.2.1,hf.2.2.2]
    norm_num

private theorem earlier_exception_data (hi : 5 ≤ i) (he : FallException H (i-2)) :
    ∃ A B C E : ℕ, PaymentEarlierRow A B C E ∧
      (f (i-3), f (i-2), f (i-1), f i) = ((A:ℝ),(B:ℝ),(C:ℝ),(E:ℝ)) ∧ f (i+1)=0 := by
  obtain ⟨row,hr⟩ := he
  have hf := hr.four_counts
  rw [show i-2-1=i-3 by omega, show i-2+1=i-1 by omega, show i-2+2=i by omega] at hf
  have hpos := hr.2
  have hoffset : row.offset ≤ 2 := by cases row <;> norm_num [FallRow.offset]
  have hzero := (profile_eq_zero_iff H _).mpr (show H.sum < i+1 by omega)
  cases row
  case zeroOne =>
    exfalso
    rw [hr.1.weight] at hpos
    simp only [FallRow.offset, FallRow.weight] at hpos
    omega
  case oneOne => exact ⟨2,3,1,0,.twoThree,by simpa [FallRow.four] using hf,hzero⟩
  case oneLarge | zeroZeroOne =>
    exact ⟨3,3,1,0,.threeThree,by simpa [FallRow.four] using hf,hzero⟩
  case zeroOneOne => exact ⟨5,4,1,0,.fiveFour,by simpa [FallRow.four] using hf,hzero⟩
  case oneOneOne => exact ⟨5,8,5,1,.fiveEight,by simpa [FallRow.four] using hf,hzero⟩
  case zeroOneOneOne => exact ⟨13,13,6,1,.thirteen,by simpa [FallRow.four] using hf,hzero⟩
  case oneOneOneOne => exact ⟨21,18,7,1,.twentyOne,by simpa [FallRow.four] using hf,hzero⟩

private theorem earlier_exception (hM : 3 ≤ M) (hb : PaymentPoleRange M b)
    (hi : 5 ≤ i) (he : i=p+2) (hD : 0 < D) (hx : FallException H (i-2)) :
    PaymentLeftBound M b H i := by
  obtain ⟨A,B,C,E,hr,hf,hzero⟩ := earlier_exception_data hi hx
  simp only [Prod.mk.injEq] at hf
  have hlow := charge_first_lower hM hb hi he
  have hu := charge_ordinary_upper hb (show p < i by omega) (by omega)
  have hn := pathCharge_after (show p < i by omega)
  rw [hf.1,hf.2.1,hf.2.2.1] at hlow
  rw [hf.2.2.1,hf.2.2.2] at hu
  rw [hf.2.2.2,hzero,sub_zero] at hn
  have h₁ := mul_le_mul_of_nonneg_left hu hD.le
  have h₂ := mul_le_mul_of_nonneg_left hlow (payment_scalar_bounds hb).neighbour_nonneg
  have h₃ := payment_earlier_poly hb hr
  unfold PaymentLeftBound
  linarith only [h₁,h₂,h₃,hn]

/-- Every left charge after the cut has the required two-neighbour payment. -/
theorem payment_left (hM : 3 ≤ M) (hb : PaymentPoleRange M b) (hH : PositiveHost H)
    (hconst : ¬ ConstantProfile H) (hO : OrdinaryCondition H) (hG : PaymentGeometry M H)
    (hi : 5 ≤ i) (hp : p < i) (hD : 0 < D) : PaymentLeftBound M b H i := by
  obtain hh | ⟨hpos,hy,hn⟩ := charge_or_small_fall hM hb hO hG hi hp
  · exact hh
  have hy₀ : 0 ≤ y := div_nonneg (profile_nonneg H _) (profile_nonneg H _)
  by_cases hx : FallException H (i-1)
  · exact previous_exception hM hb hG hi hp hD (hy.trans_le (paymentD_le_half hb)) hx
  have hf := (fall_iff_not_exception hH hconst (show 1 ≤ i-1 by omega)).mpr hx
  by_cases hsecond : i=p+2 ∧ FallException H (i-2)
  · exact earlier_exception hM hb hi hsecond.1 hD hsecond.2
  apply left_fall_generic hM hb hi hp hy₀ hy hpos hn hf
  intro he
  exact (fall_iff_not_exception hH hconst (show 1 ≤ i-2 by omega)).mpr
    (fun hx' => hsecond ⟨he,hx'⟩)

end

end Vatter
