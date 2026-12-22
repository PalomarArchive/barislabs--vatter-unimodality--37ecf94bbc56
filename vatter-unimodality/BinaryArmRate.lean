module

public import BinaryArmWindows

/-! The rational Fibonacci upper bounds in Section 6.2. -/

@[expose] public section


namespace VatterBinaryArm

open Vatter

noncomputable section

def evenRate (e : ℕ) : ℝ := binaryFib (e+1) / binaryFib e

def freeTilt (r : ℝ) (i : ℕ) : ℝ := binaryFib (i+1) - r * binaryFib i

theorem freeTilt_step (r : ℝ) (i : ℕ) :
    freeTilt r (i+2) = freeTilt r (i+1) + freeTilt r i := by
  unfold freeTilt
  rw [show i+2+1 = (i+1)+2 by omega, binaryFib_add_two (i+1), binaryFib_add_two i]
  ring

theorem fib_mono : Monotone binaryFib := by
  intro i j hij
  unfold binaryFib
  exact_mod_cast Nat.fib_mono hij

private theorem freeTilt_at_even {e : ℕ} (he : 2 ≤ e) :
    freeTilt (evenRate e) e = 0 := by
  unfold freeTilt evenRate
  rw [div_mul_cancel₀ _ (binaryFib_pos (by omega : 0 < e)).ne', sub_self]

private theorem freeTilt_before_even {e : ℕ} (he : 2 ≤ e) (hev : Even e) :
    freeTilt (evenRate e) (e-1) = -1 / binaryFib e := by
  have h := binaryFib_cassini (e-1)
  rw [show e-1+2=e+1 by omega, show e-1+1=e by omega, hev.neg_one_pow] at h
  unfold freeTilt evenRate
  rw [show e-1+1=e by omega]
  field_simp [(binaryFib_pos (by omega : 0 < e)).ne']
  nlinarith only [h]

/-- Backward Fibonacci recurrence from an even zero. -/
theorem freeTilt_backward {e k : ℕ} (he : 2 ≤ e) (hev : Even e) (hk : k ≤ e) :
    freeTilt (evenRate e) (e-k) = (-1 : ℝ)^k * binaryFib k / binaryFib e := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp [binaryFib, freeTilt_at_even he]
      · norm_num [freeTilt_before_even he hev, binaryFib_one]
      · have h := freeTilt_step (evenRate e) (e-(k+2))
        rw [show e-(k+2)+2=e-k by omega, show e-(k+2)+1=e-(k+1) by omega] at h
        rw [ih k (by omega) (by omega), ih (k+1) (by omega) (by omega)] at h
        change freeTilt (evenRate e) (e-(k+2)) = (-1 : ℝ)^(k+2) * binaryFib (k+2) / binaryFib e
        calc
          _ = (-1 : ℝ)^k * binaryFib k / binaryFib e -
              (-1 : ℝ)^(k+1) * binaryFib (k+1) / binaryFib e := by
            rw [h]
            ring
          _ = _ := by rw [pow_succ, pow_succ, binaryFib_add_two]; ring

theorem freeTilt_nonpos {e i : ℕ} (he : 2 ≤ e) (hev : Even e) (hi : e ≤ i+1) :
    freeTilt (evenRate e) i ≤ 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      rcases (show i = e-1 ∨ i = e ∨ e < i by omega) with rfl | rfl | h
      · rw [freeTilt_before_even he hev]
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (binaryFib_pos (by omega)).le
      · exact (freeTilt_at_even he).le
      · have hrec := freeTilt_step (evenRate e) (i-2)
        rw [show i-2+2=i by omega, show i-2+1=i-1 by omega] at hrec
        rw [hrec]
        exact add_nonpos (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

private theorem freeTilt_le_one {e i : ℕ} (he : 2 ≤ e) (hev : Even e) :
    freeTilt (evenRate e) i ≤ 1 := by
  by_cases hi : i ≤ e
  · have hb := freeTilt_backward he hev (show e-i≤e by omega)
    rw [show e-(e-i)=i by omega] at hb
    rw [hb]
    apply (div_le_iff₀ (binaryFib_pos (by omega : 0 < e))).mpr
    rcases neg_one_pow_eq_or (R := ℝ) (e-i) with h | h
    · simpa [h] using fib_mono (show e-i≤e by omega)
    · rw [h, neg_one_mul, one_mul]
      exact (neg_nonpos.mpr (by unfold binaryFib; positivity)).trans
        (by unfold binaryFib; positivity)
  · exact (freeTilt_nonpos he hev (by omega : e ≤ i+1)).trans zero_le_one

private theorem deficit_tilt_drop {Y : Word} {s : ℕ}
    (hs : FirstDeficit Y s) (r : ℝ) :
    binaryTilt Y r s ≤ freeTilt r s - 1 := by
  have hs1 := firstDeficit_ge_one hs
  rw [tilt_of_positive (by omega : 0<s), hs.1 (s-1) (by omega), show s-1+1=s by omega, freeTilt]
  linarith only [hs.2]

private theorem actualTilt_le_free {Y : Word} {s i : ℕ}
    (hs : FirstDeficit Y s) (hi : i ≤ s) (r : ℝ) :
    binaryTilt Y r i ≤ freeTilt r i := by
  obtain h | rfl := hi.lt_or_eq
  · exact (binaryTilt_predeficit hs r h).le
  · linarith only [deficit_tilt_drop hs r]

/-- The actual witness is bounded by the even Fibonacci rate. -/
theorem binary_witness_le_even {Y : Word} {e v : ℕ} (hY : IsBinary Y)
    (he : 2 ≤ e) (hev : Even e) (hv : 4 ≤ v) (hev' : e ≤ v+1) :
    witnessRate 3 Y v ≤ evenRate e := by
  obtain ⟨s, hs⟩ := exists_firstDeficit Y hY
  let r := evenRate e
  let D := freeTilt r
  let W := binaryTilt Y r
  have hr : 0 ≤ r := by unfold r evenRate binaryFib; positivity
  have hs1 := firstDeficit_ge_one hs
  have hneg : W s ≤ 0 :=
    (deficit_tilt_drop hs r).trans (sub_nonpos.mpr (freeTilt_le_one he hev))
  have htail (i : ℕ) (hi : s ≤ i) : W i ≤ 0 := by
    have ht := (binary_after_deficit Y hY s hs).le (show s-1≤s by omega) hi
    exact (binaryTilt_nonpos_iff hr (by omega)).mpr
      (ht.trans ((binaryTilt_nonpos_iff hr (by omega)).mp hneg))
  have hdv : D v ≤ 0 := freeTilt_nonpos he hev hev'
  have hdnext : D (v+1) ≤ 0 := freeTilt_nonpos he hev (by omega : e ≤ v+1+1)
  have hsum : D (v-1) + D (v-2) = D v := by
    have h := freeTilt_step r (v-2)
    rw [show v-2+2=v by omega, show v-2+1=v-1 by omega] at h
    exact h.symm
  have hnext : D v + D (v-1) = D (v+1) := by
    have h := freeTilt_step r (v-1)
    rw [show v-1+2=v+1 by omega, show v-1+1=v by omega] at h
    exact h.symm
  apply (witnessRate_le_iff_mul (by omega : 3<v) hr).mpr
  constructor
  · intro i hi
    apply sub_nonpos.mp
    rw [← tilt_of_positive (by omega : 0 < i)]
    by_cases hh : s ≤ i
    · exact htail i hh
    · exact (actualTilt_le_free hs (by omega : i≤s) r).trans
        (freeTilt_nonpos he hev (by omega))
  · intro d hd hd3
    apply sub_nonpos.mp
    rw [← window_tilt (by omega : d≤v)]
    have hterms : W v ≤ 0 ∧ W v + W (v-1) ≤ 0 ∧ W v + W (v-1) + W (v-2) ≤ 0 := by
      by_cases hx : v ≤ s
      · have h0 : W v ≤ D v := actualTilt_le_free hs hx r
        have h1 : W (v-1) ≤ D (v-1) := actualTilt_le_free hs (by omega) r
        have h2 : W (v-2) ≤ D (v-2) := actualTilt_le_free hs (by omega) r
        exact ⟨by linarith only [h0, hdv], by linarith only [h0, h1, hnext, hdnext],
          by linarith only [h0, h1, h2, hsum, hdv]⟩
      · have h0 := htail v (by omega)
        have h1 := add_nonpos h0 (htail (v-1) (by omega))
        refine ⟨h0, h1, ?_⟩
        by_cases hy : s ≤ v-2
        · exact add_nonpos h1 (htail (v-2) hy)
        · have hb1 : W (v-1) ≤ D (v-1) := actualTilt_le_free hs (by omega) r
          have hb2 : W (v-2) ≤ D (v-2) := actualTilt_le_free hs (by omega) r
          linarith only [h0, hb1, hb2, hsum, hdv]
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl | rfl | rfl
    · simpa [Finset.sum_range_succ, W] using hterms.1
    · simpa [Finset.sum_range_succ, W] using hterms.2.1
    · simpa [Finset.sum_range_succ, W] using hterms.2.2

theorem binary_witness_cap_four {Y : Word} {v : ℕ} (hY : IsBinary Y) (hv : 4 ≤ v) :
    witnessRate 3 Y v ≤ (5:ℝ)/3 := by
  have h := binary_witness_le_even hY (by omega : 2≤4) (by decide : Even 4) hv (by omega)
  norm_num [evenRate, binaryFib, Nat.fib] at h
  exact h

theorem binary_witness_cap_five {Y : Word} {v : ℕ} (hY : IsBinary Y) (hv : 5 ≤ v) :
    witnessRate 3 Y v ≤ (13:ℝ)/8 := by
  have h := binary_witness_le_even (v := v) hY (by omega : 2≤6) (by decide : Even 6)
    (by omega) (by omega)
  norm_num [evenRate, binaryFib, Nat.fib] at h
  exact h

end

end VatterBinaryArm

#print axioms VatterBinaryArm.freeTilt_backward
#print axioms VatterBinaryArm.binary_witness_le_even
#print axioms VatterBinaryArm.binary_witness_cap_four
#print axioms VatterBinaryArm.binary_witness_cap_five

