module

public import BinaryArmGain

/-! The single and paired signs of the binary arm in Section 6.2. -/

@[expose] public section


namespace VatterBinaryArm

open PowerSeries Set Vatter VatterSigns

noncomputable section

private theorem rate_ge_one {b : ℝ} (hb : 0 ≤ b) : 1 ≤ pathRate b := by
  unfold pathRate path
  exact le_add_of_nonneg_right (by positivity)

private theorem earlier_tilt {Y : Word} {s v i : ℕ} (hY : IsBinary Y) (hs : FirstDeficit Y s)
    (hv : 4 ≤ v) (hsup : v ≤ Y.sum) (hi : s ≤ i) (hiv : i ≤ v-3) {r : ℝ}
    (hr : r ≤ witnessRate 3 Y v) :
    0 ≤ binaryTilt Y r i := by
  have hs1 := firstDeficit_ge_one hs
  have h := hr.trans (binary_earlier_ratio hY hs hv (by omega) hsup (by omega)
    (by omega : i ≤ v-2))
  have hd := (profile_pos_iff Y (i-1)).mpr (by omega)
  rw [tilt_of_positive (by omega : 0<i), sub_nonneg]
  exact (le_div_iff₀ hd).mp h

private theorem freeTilt_at {e i : ℕ} (he : 2 ≤ e) (hev : Even e) (hi : i ≤ e) :
    freeTilt (evenRate e) i = (-1 : ℝ)^(e-i) * binaryFib (e-i) / binaryFib e := by
  have h := freeTilt_backward he hev (show e-i≤e by omega)
  rwa [show e-(e-i) = i by omega] at h

private theorem freeTilt_even_nonneg {e i : ℕ} (he : 2 ≤ e) (hev : Even e) (hi : i ≤ e)
    (hiv : Even i) : 0 ≤ freeTilt (evenRate e) i := by
  rw [freeTilt_at he hev hi]
  have hh : Even (e-i) := (Nat.even_sub hi).mpr (iff_of_true hev hiv)
  rw [hh.neg_one_pow, one_mul]
  unfold binaryFib
  positivity

private theorem freeTilt_pair_nonneg {e i : ℕ} {b : ℝ}
    (he : 2 ≤ e) (hev : Even e) (hi : 0 < i) (hiv : i+3 ≤ e)
    (hodd : Odd i) (hb : (2:ℝ)/3 ≤ b) :
    0 ≤ freeTilt (evenRate e) i + b * freeTilt (evenRate e) (i-1) := by
  have ho : Odd (e-i) := Nat.Even.sub_odd (by omega) hev hodd
  have hh : Even (e-(i-1)) := by
    rw [show e-(i-1)=e-i+1 by omega]
    exact ho.add_one
  rw [freeTilt_at he hev (by omega : i≤e), freeTilt_at he hev (by omega : i-1≤e),
    ho.neg_one_pow, hh.neg_one_pow, one_mul, neg_one_mul, show e-(i-1)=e-i+1 by omega]
  have h := binaryFib_three_halves (e-i-2)
  rw [show e-i-2+2=e-i by omega, show e-i-2+3=e-i+1 by omega] at h
  have hh' := mul_le_mul_of_nonneg_right hb (by unfold binaryFib; positivity :
    0 ≤ binaryFib (e-i+1))
  have hfin : binaryFib (e-i) ≤ b * binaryFib (e-i+1) := by linarith only [h, hh']
  rw [← mul_div_assoc, ← add_div]
  exact div_nonneg (by linarith only [hfin]) (binaryFib_pos (by omega)).le

private theorem smoothed_predeficit {Y : Word} {s e i : ℕ} {b : ℝ}
    (hs : FirstDeficit Y s) (he : 2 ≤ e) (hev : Even e)
    (hb : (2:ℝ)/3 ≤ b) (hi : i < s) (hiv : i+3 ≤ e) :
    0 ≤ smoothedWord b (evenRate e) Y i := by
  let r := evenRate e
  have hb₀ : 0 ≤ b := by linarith
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      by_cases hi₀ : i = 0
      · subst i
        simp
      have hi' : 0 < i := by omega
      rw [smoothedWord_step b r Y hi', binaryTilt_predeficit hs r hi]
      change 0 ≤ freeTilt r i + b * smoothedWord b r Y (i-1)
      by_cases heven : Even i
      · exact add_nonneg (freeTilt_even_nonneg he hev (by omega) heven)
          (mul_nonneg hb₀ (ih (i-1) (by omega) (by omega) (by omega)))
      · have hodd : Odd i := Nat.not_even_iff_odd.mp heven
        have hp := freeTilt_pair_nonneg he hev hi' hiv hodd hb
        by_cases hi₁ : i = 1
        · subst i
          simpa [r, show freeTilt (evenRate e) 0 = 1 by simp [freeTilt, binaryFib]] using hp
        · rw [smoothedWord_step b r Y (show 0 < i-1 by omega),
            binaryTilt_predeficit hs r (show i-1<s by omega)]
          change 0 ≤ freeTilt r i + b * (freeTilt r (i-1) + b * smoothedWord b r Y (i-1-1))
          have hlast := ih (i-1-1) (by omega) (by omega) (by omega)
          have hh := mul_nonneg hb₀ (mul_nonneg hb₀ hlast)
          linarith only [hp, hh]

private theorem single_shift_sign {Y : Word} {v i : ℕ} {b : ℝ} (hY : IsBinary Y)
    (hv : 4 ≤ v) (hsup : v ≤ Y.sum) (hb : (2:ℝ)/3 ≤ b) (hi : i ≤ v-3) :
    0 ≤ smoothedWord b (witnessRate 3 Y v) Y i := by
  obtain ⟨s,hs⟩ := exists_firstDeficit Y hY
  let e := 2 * ((v+1)/2)
  have he₀ : v ≤ e := by dsimp [e]; omega
  have he₁ : e ≤ v+1 := by dsimp [e]; omega
  have hev : Even e := ⟨(v+1)/2, by dsimp [e]; omega⟩
  have hcap := binary_witness_le_even hY (by omega : 2≤e) hev hv he₁
  have hb₀ : 0 ≤ b := by linarith
  induction i with
  | zero => simp
  | succ i ih =>
      by_cases h : i+1 < s
      · exact (smoothed_predeficit hs (by omega : 2≤e) hev hb h (by omega)).trans
          (smoothedWord_anti hb₀ Y (i+1) hcap)
      · rw [smoothedWord_step b _ Y (by omega : 0 < i+1), Nat.add_sub_cancel]
        exact add_nonneg (earlier_tilt hY hs hv hsup (by omega) hi le_rfl)
          (mul_nonneg hb₀ (ih (by omega)))

/-- The complete single-order gain sign for the upper pole range. -/
theorem binary_arm_single {Y : Word} {v : ℕ} {b : ℝ} (hY : IsBinary Y) (hv : 4 ≤ v)
    (hb : b ∈ Icc (2/3 : ℝ) 1) (hl : pathRate b < witnessRate 3 Y v) :
    SingleGainSigns 3 b (witnessRate 3 Y v) Y v := by
  have hb₀ : 0 ≤ b := by linarith [hb.1]
  have hsup := witness_in_support (by omega : 3<v) ((rate_ge_one hb₀).trans_lt hl)
  intro j hj
  exact ternary_from_binary_components hb₀
    (fun i hi => binary_component_nonnegative hY hv hsup (hi.trans hj))
    (fun _ => single_shift_sign hY hv hsup hb.1 (by omega))

private theorem fib_eight_fifths {i : ℕ} (hi : 4 ≤ i) :
    (8:ℝ)/5 * binaryFib i ≤ binaryFib (i+1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      rcases (show i=4 ∨ i=5 ∨ 6≤i by omega) with rfl | rfl | hi6
      · norm_num [binaryFib, Nat.fib]
      · norm_num [binaryFib, Nat.fib]
      · obtain ⟨k, rfl⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
        rw [show k+2+1 = k+1+2 by omega, binaryFib_add_two (k+1), binaryFib_add_two k]
        rw [mul_add]
        have h := ih (k+1) (by omega) (by omega)
        rw [show k+1+1 = k+2 by omega, binaryFib_add_two k] at h
        exact add_le_add (ih k (by omega) (by omega)) h

private theorem low_rates {Y : Word} {v : ℕ} {b : ℝ} (hY : IsBinary Y) (hv : 5 ≤ v)
    (hb : b ∈ Icc (0 : ℝ) (2/3)) (hl : pathRate b < witnessRate 3 Y v) :
    let r := pairedArmRate b (3/4) (witnessRate 3 Y v)
    r ≤ witnessRate 3 Y v ∧ r ≤ 8/5 ∧ r ≤ 3/2+b/8 := by
  have hc := binary_witness_cap_five hY hv
  have hp := path_le_linear (show b ∈ Icc (0:ℝ) 1 from ⟨hb.1, by linarith [hb.2]⟩)
  unfold pairedArmRate pathRate
  unfold pathRate at hl
  exact ⟨by linarith only [hl], by linarith only [hc,hp,hb.2],
    by linarith only [hc,hp,hb.2]⟩

private theorem paired_shift_sign {Y : Word} {v i : ℕ} {b : ℝ}
    (hY : IsBinary Y) (hv : 5 ≤ v) (hb : b ∈ Icc (0 : ℝ) (2/3))
    (hl : pathRate b < witnessRate 3 Y v) (hi : 2 ≤ i) (hiv : i ≤ v-3) :
    0 ≤ smoothedWord b (pairedArmRate b (3/4) (witnessRate 3 Y v)) Y i := by
  obtain ⟨s, hs⟩ := exists_firstDeficit Y hY
  let r := pairedArmRate b (3/4) (witnessRate 3 Y v)
  have hsup := witness_in_support (by omega : 3<v) ((rate_ge_one hb.1).trans_lt hl)
  have hs2 := firstDeficit_ge_two hs (by omega : 0<Y.sum)
  have hs3 : 3 ≤ s := by
    by_contra! h
    have hse : s = 2 := by omega
    have hw : witnessRate 3 Y v ≤ binaryRatio Y 2 :=
      binary_earlier_ratio hY hs (by omega) (by omega) hsup (by omega) (by omega)
    have hz := hs.2
    rw [hse] at hz
    norm_num [binaryFib, Nat.fib] at hz
    rw [binaryRatio, show 2-1=1 by decide, profile_one (by omega : 0<Y.sum), div_one] at hw
    linarith only [hz, hw, hl, rate_ge_one hb.1]
  obtain ⟨hrL, hr₁, hr₂⟩ := low_rates hY hv hb hl
  change r ≤ witnessRate 3 Y v at hrL
  change r ≤ 8/5 at hr₁
  change r ≤ 3/2+b/8 at hr₂
  have hbase₁ : smoothedWord b r Y 1 = 1+b-r := by
    rw [smoothedWord_step b r Y (by omega : 0<1), binaryTilt_one Y r (by omega),
      show 1-1=0 by decide, smoothedWord_zero]
    ring
  have hbase₂ : smoothedWord b r Y 2 = 2+b+b^2-r*(1+b) := by
    rw [smoothedWord_step b r Y (by omega : 0<2),
      binaryTilt_predeficit hs r (by omega : 2<s), show 2-1=1 by decide, hbase₁]
    norm_num [freeTilt, binaryFib, Nat.fib]
    ring
  have hnon₂ : 0 ≤ smoothedWord b r Y 2 := by
    rw [hbase₂]
    have hh := mul_le_mul_of_nonneg_right hr₁ (by linarith [hb.1] : 0 ≤ 1+b)
    nlinarith only [hh, sq_nonneg (b-(3:ℝ)/10)]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      by_cases h2 : i = 2
      · subst i
        exact hnon₂
      have prev := ih (i-1) (by omega) (by omega) (by omega)
      by_cases hafter : s ≤ i
      · rw [smoothedWord_step b r Y (by omega : 0<i)]
        exact add_nonneg (earlier_tilt hY hs (by omega) hsup hafter hiv hrL)
          (mul_nonneg hb.1 prev)
      · by_cases h3 : i = 3
        · subst i
          rw [smoothedWord_step b r Y (by omega : 0<3),
            binaryTilt_predeficit hs r (by omega : 3<s), show 3-1=2 by decide, hbase₂]
          norm_num [binaryFib, Nat.fib]
          have hlin := mul_le_mul_of_nonneg_right hr₂
            (by nlinarith [hb.1, sq_nonneg b] : 0 ≤ 2+b+b^2)
          have hp := mul_nonneg hb.1 (show 0 ≤ 2-5*b+7*b^2 by
            nlinarith only [sq_nonneg (b-(5:ℝ)/14)])
          linarith only [hlin, hp]
        · rw [smoothedWord_step b r Y (by omega : 0<i),
            binaryTilt_predeficit hs r (by omega : i<s)]
          have hrat := (mul_le_mul_of_nonneg_right hr₁ (by
            unfold binaryFib; positivity : 0 ≤ binaryFib i)).trans (fib_eight_fifths (by omega))
          exact add_nonneg (sub_nonneg.mpr hrat) (mul_nonneg hb.1 prev)

/-- The weight-three-quarters binary paired test from degree five onward. -/
theorem binary_arm_paired {Y : Word} {v j : ℕ} {b : ℝ} (hY : IsBinary Y)
    (hb : b ∈ Icc (0 : ℝ) (2/3)) (hl : pathRate b < witnessRate 3 Y v)
    (hj : 5 ≤ j) (hjv : j ≤ v) :
    0 ≤ appliedGainCoeff 3 b (pairedArmRate b (3/4) (witnessRate 3 Y v)) Y j := by
  let r := pairedArmRate b (3/4) (witnessRate 3 Y v)
  have hsup := witness_in_support (by omega : 3<v) ((rate_ge_one hb.1).trans_lt hl)
  have hr : r ≤ witnessRate 3 Y v := (low_rates hY (by omega) hb hl).1
  apply ternary_from_binary_components hb.1
  · intro i hi
    by_cases hi₀ : i=0
    · subst i
      simp
    · rw [tilt_coeff (by omega : 0<i)]
      have ht := binary_component_nonnegative hY (by omega : 4≤v) hsup (hi.trans hjv)
      rw [tilt_coeff (by omega : 0<i)] at ht
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hr
        (coeff_binary_gain_nonneg Y hY (i-1))) _).trans' ht
  · intro _
    exact paired_shift_sign hY (by omega) hb hl (by omega) (by omega)

end

end VatterBinaryArm

#print axioms VatterBinaryArm.binary_arm_single
#print axioms VatterBinaryArm.binary_arm_paired

