module

public import PaymentRight
public import FixedPole

/-! Local comparisons between the tail charges on the left arm. -/

@[expose] public section


namespace Vatter

open Set

noncomputable section

/-- The left-side estimate that pays the possible loss at the middle coefficient. -/
def PaymentLeftBound (M : ℕ) (b : ℝ) (H : Word) (i : ℕ) : Prop :=
  pathCharge M b H (i+1) + paymentL M b * pathCharge M b H (i-1) ≥
    paymentD M b * pathCharge M b H i

/-- The history of coefficients in the series with geometric denominator. -/
private def paymentHistory (M : ℕ) (b : ℝ) (H : Word) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (n+1), b^(n-j)*profile (some H) j) + b^n*pathCorrection M b

private theorem payment_filter_succ (M : ℕ) (b l : ℝ) (H : Word) (n : ℕ) :
    filteredCoeff b l (pathCorrection M b) (some H) (n+1) =
      profile (some H) (n+1) - (l-b)*paymentHistory M b H n :=
  filteredCoeff_succ_sum _ _ _ _ _

private theorem history_head {M n : ℕ} {b : ℝ} {H : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) : profile (some H) n ≤ paymentHistory M b H n := by
  have hs : 0 ≤ ∑ j ∈ Finset.range n, b^(n-j)*profile (some H) j :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hb.1.1 _) (profile_nonneg H _)
  have hγ := mul_nonneg (pow_nonneg hb.1.1 n) (pathCorrection_nonneg (show 2 ≤ M by omega) hb.1)
  unfold paymentHistory
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  linarith only [hs,hγ]

private theorem history_two {M n : ℕ} {b : ℝ} {H : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) :
    profile (some H) (n+1) + b*profile (some H) n ≤ paymentHistory M b H (n+1) := by
  have hs : 0 ≤ ∑ j ∈ Finset.range n, b^(n+1-j)*profile (some H) j :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hb.1.1 _) (profile_nonneg H _)
  have hγ := mul_nonneg (pow_nonneg hb.1.1 (n+1)) (pathCorrection_nonneg (show 2 ≤ M by omega) hb.1)
  unfold paymentHistory
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, Nat.add_sub_cancel_left,
    pow_zero, one_mul, pow_one]
  linarith only [hs,hγ]

theorem charge_zero_through {M i : ℕ} {b : ℝ} {H : Word} (hi : i ≤ pathCut M b H) :
    pathCharge M b H i = 0 := by
  cases i with
  | zero => simp [pathCharge, pathChargeSeries, pathTail]
  | succ i =>
      rw [pathCharge_succ]
      simp [pathTail, show ¬pathCut M b H < i+1 by omega, show ¬pathCut M b H < i by omega]

theorem charge_ordinary_upper {M i : ℕ} {b : ℝ} {H : Word}
    (hb : PaymentPoleRange M b) (hp : pathCut M b H < i) (hi : 3 ≤ i) :
    pathCharge M b H i ≤ pathRate b*profile (some H) (i-1)-profile (some H) i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  by_cases hn : pathCut M b H = n
  · subst n
    rw [pathCharge_first]
    have hc := pathCoeff_pos_at_cut (by omega : 2 ≤ pathCut M b H)
    rw [pathCoeff, filteredCoeff_step _ _ _ _ (by omega)]
    exact (neg_le_neg (le_add_of_nonneg_left (mul_nonneg hb.1.1 hc.le))).trans_eq (by ring)
  · rw [pathCharge_after (by omega : pathCut M b H < n)]

theorem charge_cut_head {M i : ℕ} {b : ℝ} {H : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) (hi : 5 ≤ i) (he : i=pathCut M b H+1) :
    pathDelta b*profile (some H) (i-2) < profile (some H) (i-1) := by
  have hc := pathCoeff_pos_at_cut (by omega : 2 ≤ pathCut M b H)
  rw [show pathCut M b H = i-2+1 by omega, pathCoeff, payment_filter_succ] at hc
  rw [show i-2+1=i-1 by omega] at hc
  have hh := history_head (n:=i-2) (H:=H) hM hb
  have ht := mul_le_mul_of_nonneg_left hh (by linarith only [(pathDelta_bounds hb.1).1] :
    0 ≤ pathDelta b)
  change 0 < _ - pathDelta b * _ at hc
  exact ht.trans_lt (sub_pos.mp hc)

theorem charge_cut_two {M i : ℕ} {b : ℝ} {H : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) (hi : 5 ≤ i) (he : i=pathCut M b H+1) :
    pathDelta b*(profile (some H) (i-2)+b*profile (some H) (i-3)) < profile (some H) (i-1) := by
  have hc := pathCoeff_pos_at_cut (by omega : 2 ≤ pathCut M b H)
  rw [show pathCut M b H = i-3+1+1 by omega, pathCoeff, payment_filter_succ] at hc
  rw [show i-3+1+1=i-1 by omega] at hc
  have hh := history_two (n:=i-3) (H:=H) hM hb
  rw [show i-3+1=i-2 by omega] at hh hc
  have ht := mul_le_mul_of_nonneg_left hh (by linarith only [(pathDelta_bounds hb.1).1] :
    0 ≤ pathDelta b)
  change 0 < _ - pathDelta b * _ at hc
  exact ht.trans_lt (sub_pos.mp hc)

theorem charge_first_lower {M i : ℕ} {b : ℝ} {H : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) (hi : 5 ≤ i) (he : i=pathCut M b H+2) :
    pathDelta b*(profile (some H) (i-2)+b*profile (some H) (i-3)) - profile (some H) (i-1)
      ≤ pathCharge M b H (i-1) := by
  rw [show i-1=pathCut M b H+1 by omega, pathCharge_first,
    show pathCut M b H=i-3+1 by omega, pathCoeff, payment_filter_succ,
    show i-3+1+1=i-1 by omega]
  have hh := history_two (n:=i-3) (H:=H) hM hb
  rw [show i-3+1=i-2 by omega] at hh ⊢
  have ht := mul_le_mul_of_nonneg_left hh (by linarith only [(pathDelta_bounds hb.1).1] :
    0 ≤ pathDelta b)
  change _ ≤ -(_ - pathDelta b * _)
  linarith only [ht]

theorem ordinaryRatio_mul_prev (H : Word) {i : ℕ} (hi : 0 < i) :
    ordinaryRatio H i * profile (some H) (i-1) = profile (some H) i := by
  unfold ordinaryRatio
  by_cases h : profile (some H) (i-1) = 0
  · have hw := (profile_eq_zero_iff H _).mp h
    rw [h, mul_zero, (profile_eq_zero_iff H _).mpr (by omega)]
  · exact div_mul_cancel₀ _ h

private theorem filter_nonneg_at_step {M i : ℕ} {b u : ℝ} {H : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) (hO : OrdinaryCondition H) (hG : PaymentGeometry M H)
    (hi : 2 ≤ i) (hu : 1 < u) (ht : u ≤ pathRate b)
    (hfi : 0 < profile (some H) i)
    (he : u*profile (some H) i = profile (some H) (i+1)) :
    0 ≤ filteredCoeff b u (pathCorrection M b) (some H) i := by
  let S := {l : ℝ | 0 ≤ filteredCoeff b l (pathCorrection M b) (some H) i}
  have hs : IsClosed S :=
    isClosed_le continuous_const
      (continuous_filteredCoeff continuous_const continuous_id continuous_const _ _)
  have hsub : Ioo (1:ℝ) u ⊆ S := by
    intro l hl
    have hpost := fixedPole_smoothedPost hM hb.1
      (hb.1.2.trans hl.1.le) (hl.2.le.trans ht) hO hG
    change 0 ≤ filteredCoeff b l (pathCorrection M b) (some H) i
    exact le_of_not_gt fun hn =>
      ((mul_lt_mul_of_pos_right hl.2 hfi).trans_eq he).not_ge (hpost i hi hn.le)
  have hmem : u ∈ closure (Ioo (1:ℝ) u) := by rw [closure_Ioo hu.ne]; exact ⟨hu.le,le_rfl⟩
  exact closure_minimal hsub hs hmem

private theorem charge_pay_rising {M i : ℕ} {b u : ℝ} {H : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) (hO : OrdinaryCondition H) (hG : PaymentGeometry M H)
    (hi : 3 ≤ i) (hp : pathCut M b H < i) (hu : 1 < u)
    (he : u*profile (some H) i = profile (some H) (i+1)) (hfi : 0 < profile (some H) i) :
    paymentD M b*pathCharge M b H i ≤ pathCharge M b H (i+1) := by
  have hpost := path_smoothedPost (by omega : 2 ≤ M) hG hb.1
  have hstep := hpost i (by omega) (pathCoeff_nonpos_after_cut hM hb.1 hp)
  have hu' : u ≤ pathRate b := le_of_mul_le_mul_right (he ▸ hstep) hfi
  have hA := filter_nonneg_at_step hM hb hO hG (by omega) hu hu' hfi he
  have heq := payment_filter_succ M b u H (i-1)
  rw [show i-1+1=i by omega] at heq
  rw [heq, sub_nonneg] at hA
  have hV : pathTail M b H i ≤ (pathRate b-u)*paymentHistory M b H (i-1) := by
    have h := payment_filter_succ M b (pathRate b) H (i-1)
    rw [show i-1+1=i by omega] at h
    rw [pathTail, ite_eq_left hp, pathCoeff, h]
    linarith only [hA]
  have hZ : pathCharge M b H i ≤ pathTail M b H i := by
    have h := pathCharge_succ M b H (i-1)
    rw [show i-1+1=i by omega] at h
    have hmul := mul_nonneg hb.1.1 (pathTail_nonneg hM hb.1 H (i-1))
    linarith only [h,hmul]
  have hpos : 0 ≤ u-b := by linarith only [hu,hb.1.2]
  calc
    _ ≤ (u-b)*pathCharge M b H i :=
      mul_le_mul_of_nonneg_right
        ((paymentD_le_one_sub hb).trans (by linarith only [hu]))
        (pathCharge_nonneg hM hb.1 hpost _)
    _ ≤ (u-b)*pathTail M b H i := mul_le_mul_of_nonneg_left hZ hpos
    _ ≤ (u-b)*((pathRate b-u)*paymentHistory M b H (i-1)) :=
      mul_le_mul_of_nonneg_left hV hpos
    _ = (pathRate b-u)*((u-b)*paymentHistory M b H (i-1)) := by ring
    _ ≤ (pathRate b-u)*profile (some H) i :=
      mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hu')
    _ = _ := by rw [pathCharge_after hp, sub_mul, he]

/-- Outside the small falling ratios, the charge estimate already follows from the post bound. -/
theorem charge_or_small_fall {M i : ℕ} {b : ℝ} {H : Word} (hM : 3 ≤ M)
    (hb : PaymentPoleRange M b) (hO : OrdinaryCondition H) (hG : PaymentGeometry M H)
    (hi : 5 ≤ i) (hp : pathCut M b H < i) :
    PaymentLeftBound M b H i ∨
      (0 < profile (some H) (i-1) ∧ ordinaryRatio H i < paymentD M b ∧
        ordinaryRatio H i*pathCharge M b H i ≤ pathCharge M b H (i+1)) := by
  have hpost := path_smoothedPost (by omega : 2 ≤ M) hG hb.1
  have hz := pathCharge_nonneg hM hb.1 hpost
  have hL := (payment_scalar_bounds hb).neighbour_nonneg
  have hfinish (h : paymentD M b*pathCharge M b H i ≤ pathCharge M b H (i+1)) :
      PaymentLeftBound M b H i := by
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hL (hz _)))
  by_cases hzi : pathCharge M b H i ≤ 0
  · left
    apply hfinish
    rw [le_antisymm hzi (hz _), mul_zero]
    exact hz _
  have hupper := charge_ordinary_upper hb hp (by omega)
  have hprev : 0 < profile (some H) (i-1) := by
    by_contra! hh
    rw [le_antisymm hh (profile_nonneg H _),mul_zero] at hupper
    linarith only [hupper,hzi,profile_nonneg H i]
  let y := ordinaryRatio H i
  let u := ordinaryRatio H (i+1)
  have hy : 0 ≤ y := div_nonneg (profile_nonneg H _) (profile_nonneg H _)
  have huy : u*profile (some H) i = profile (some H) (i+1) := by
    simpa using ordinaryRatio_mul_prev H (show 0 < i+1 by omega)
  have hyy := ordinaryRatio_mul_prev H (show 0 < i by omega)
  change y*profile (some H) (i-1) = _ at hyy
  by_cases hstep : profile (some H) (i+1) ≤ y*profile (some H) i
  · have hn : y*pathCharge M b H i ≤ pathCharge M b H (i+1) := by
      rw [pathCharge_after hp]
      calc
        _ ≤ y*(pathRate b*profile (some H) (i-1)-profile (some H) i) :=
          mul_le_mul_of_nonneg_left hupper hy
        _ = pathRate b*(y*profile (some H) (i-1))-y*profile (some H) i := by ring
        _ ≤ _ := by rw [hyy]; exact sub_le_sub_left hstep _
    obtain hh | hh := le_or_gt (paymentD M b) y
    · exact Or.inl (hfinish ((mul_le_mul_of_nonneg_right hh (hz _)).trans hn))
    · exact Or.inr ⟨hprev, hh, hn⟩
  have hy₁ : 1 < y := by
    by_contra! hle
    have hh := ordinary_step_at_most_one hO hle (i-2)
    rw [show i-2+2=i by omega, show i-2+1=i-1 by omega, show i-2+3=i+1 by omega] at hh
    exact hstep (hh hyy.ge)
  have hu : 1 < u := hy₁.trans (lt_of_not_ge fun h =>
    hstep (huy.ge.trans (mul_le_mul_of_nonneg_right h (profile_nonneg H _))))
  have hf : 0 < profile (some H) i := hyy ▸ mul_pos (zero_lt_one.trans hy₁) hprev
  exact Or.inl (hfinish (charge_pay_rising hM hb hO hG (by omega) hp hu huy hf))

end

end Vatter
