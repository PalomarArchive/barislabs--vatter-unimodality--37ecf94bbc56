module

public import BinaryRatios
public import FilterPath

/-!
# The geometric comparison on unrestricted binary counts

On the lower interval every ordinary input difference is positive. On
the upper interval the inhomogeneous Fibonacci recurrence rules out a
first re-entry by looking back through four terms.
-/

@[expose] public section


namespace Vatter

open PowerSeries Set

private noncomputable def freeBinarySeries (b : ℝ) : PowerSeries ℝ :=
  smoothFactor b (pathRate b) * (unrestrictedBinary + C (pathCorrection 3 b))

/-- Geometric path coefficients of the unrestricted binary sequence. -/
@[no_expose] noncomputable def freeBinaryCoeff (b : ℝ) (i : ℕ) : ℝ := coeff i (freeBinarySeries b)

/-- The ceiling-three correction's denominator. -/
def binaryDen (b : ℝ) : ℝ := 1+b+b^2-b^3

/-- The coefficient of the inhomogeneous term in the free binary recurrence. -/
noncomputable def binaryForcing (b : ℝ) : ℝ := pathDelta b / binaryDen b

private theorem binaryDen_ge_one {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) : 1 ≤ binaryDen b := by
  have h := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb.2)
  unfold binaryDen
  nlinarith only [h, hb.1]

theorem binaryForcing_mem {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    0 < binaryForcing b ∧ binaryForcing b ≤ 1 := by
  have hden := binaryDen_ge_one hb
  have hpos : 0 < binaryDen b := lt_of_lt_of_le zero_lt_one hden
  have hd := pathDelta_bounds hb
  exact ⟨div_pos (by linarith [hd.1]) hpos, (div_le_one₀ hpos).mpr (hd.2.trans hden)⟩

private theorem pathCorrection_three (b : ℝ) : pathCorrection 3 b = b^3 / binaryDen b := by
  unfold pathCorrection binaryDen
  congr 1
  simp [bracket_eq_sum, Finset.sum_range_succ]

@[simp] theorem freeBinaryCoeff_zero (b : ℝ) : freeBinaryCoeff b 0 = 1+pathCorrection 3 b := by
  unfold freeBinaryCoeff freeBinarySeries
  rw [coeff_mul_range]
  simp only [zero_add, Finset.sum_range_one, Nat.zero_sub, coeff_smooth_zero, map_add,
    coeff_unrestrictedBinary, binaryFib_one, coeff_zero_C, one_mul]

private theorem freeBinaryCoeff_succ_sub (b : ℝ) (n : ℕ) :
    freeBinaryCoeff b (n+1)-b*freeBinaryCoeff b n =
      binaryFib (n+2) - pathRate b * (binaryFib (n+1) +
        if n = 0 then pathCorrection 3 b else 0) := by
  have h : tiltFactor b * freeBinarySeries b =
      tiltFactor (pathRate b) * (unrestrictedBinary + C (pathCorrection 3 b)) := by
    rw [freeBinarySeries, ← mul_assoc, tilt_smoothFactor]
  have hc := congrArg (coeff (R := ℝ) (n+1)) h
  simp only [coeff_tilt_succ, map_add, coeff_succ_C, coeff_unrestrictedBinary, add_zero] at hc
  rw [coeff_C] at hc
  exact hc

theorem freeBinaryCoeff_step (b : ℝ) {n : ℕ} (hn : 0 < n) :
    freeBinaryCoeff b (n+1) = b*freeBinaryCoeff b n +
      (binaryFib (n+2)-pathRate b * binaryFib (n+1)) := by
  have h := freeBinaryCoeff_succ_sub b n
  rw [ite_eq_right hn.ne', add_zero] at h
  linarith

theorem freeBinaryCoeff_one_nonneg {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ freeBinaryCoeff b 1 := by
  have h := freeBinaryCoeff_succ_sub b 0
  simp only [zero_add, freeBinaryCoeff_zero, binaryFib_one, binaryFib_two, ite_true] at h
  have hcost := pathDelta_correction_le_one (by decide : 3 ≤ 3) hb
  unfold pathDelta at hcost
  nlinarith only [h, hcost]

private theorem freeBinaryCoeff_two_lower {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    2-pathRate b ≤ freeBinaryCoeff b 2 := by
  rw [show (2 : ℕ) = 1+1 by rfl, freeBinaryCoeff_step b (by decide : 0 < 1)]
  have h := mul_nonneg hb.1 (freeBinaryCoeff_one_nonneg hb)
  have h3 : binaryFib 3 = 2 := by rw [show (3 : ℕ) = 1+2 by rfl, binaryFib_add_two]; norm_num
  rw [h3, binaryFib_two, mul_one]
  linarith only [h]

theorem freeBinaryCoeff_two_bound {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    (7 : ℝ)/20 ≤ freeBinaryCoeff b 2 := by
  have hr := path_le_linear hb
  have hl := freeBinaryCoeff_two_lower hb
  unfold pathRate at *
  linarith only [hl, hr, hb.2]

theorem freeBinaryCoeff_three_bound {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    (1 : ℝ)/20 ≤ freeBinaryCoeff b 3 := by
  have h3 : binaryFib 3 = 2 := by rw [show (3 : ℕ) = 1+2 by rfl, binaryFib_add_two]; norm_num
  have h4 : binaryFib 4 = 3 := by
    rw [show (4 : ℕ) = 2+2 by rfl, binaryFib_add_two, binaryFib_two, h3]
    norm_num
  rw [show (3 : ℕ) = 2+1 by rfl, freeBinaryCoeff_step b (by decide : 0 < 2), h4, h3]
  have h := mul_le_mul_of_nonneg_left (freeBinaryCoeff_two_lower hb) hb.1
  have ht := path_le_linear hb
  have hbt : b * pathRate b ≤ b*(1+13*b/20) :=
    mul_le_mul_of_nonneg_left (by unfold pathRate; linarith only [ht]) hb.1
  have hbq := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
  unfold pathRate at *
  nlinarith only [h, ht, hbt, hbq, hb.2]

private theorem freeBinary_forcing_rec {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    freeBinaryCoeff b (n+3) = freeBinaryCoeff b (n+2) + freeBinaryCoeff b (n+1) -
      binaryForcing b*b^(n+2) := by
  let S := smoothFactor b (pathRate b)
  let γ := pathCorrection 3 b
  let L : PowerSeries ℝ := 1-X-X^2
  have hL : L * freeBinarySeries b = S * C (1+γ) - X*(S*C γ) - X^2*(S*C γ) := by
    have h : L * unrestrictedBinary = 1 := unrestrictedBinary_inv
    change L * (S * (unrestrictedBinary + C γ)) = _
    rw [show L * (S * (unrestrictedBinary + C γ)) =
        S * (L * unrestrictedBinary) + S * L * C γ by ring, h]
    dsimp [L]
    rw [map_add, map_one]
    ring
  have hcc : coeff (n+3) (L * freeBinarySeries b) =
      freeBinaryCoeff b (n+3)-freeBinaryCoeff b (n+2)-freeBinaryCoeff b (n+1) := by
    rw [show L = -kernel 2 by dsimp [L]; rw [kernel_two]; ring, neg_mul,
      map_neg, show n+3 = (n+1)+2 by omega, coeff_binary_kernel_mul]
    unfold freeBinaryCoeff
    ring
  have hδ : b-pathRate b = -pathDelta b := by unfold pathDelta; ring
  have hshift := coeff_X_pow_mul (S*C γ) 1 (n+2)
  simp only [pow_one] at hshift
  have ht : coeff (n+3) (L * freeBinarySeries b) =
      -pathDelta b * b^n * (b^2*(1+γ)-(1+b)*γ) := by
    rw [hL, map_sub, map_sub, hshift, show n+3 = (n+1)+2 by omega, coeff_X_pow_mul,
      coeff_mul_C, coeff_mul_C, coeff_mul_C]
    dsimp [S]
    rw [show n+1+2 = (n+2)+1 by omega, coeff_smooth_succ, coeff_smooth_succ,
      coeff_smooth_succ, hδ, show b^(n+2) = b^n*b^2 by rw [pow_add],
      pow_succ b n]
    ring
  have he : b^2*(1+γ)-(1+b)*γ = b^2/binaryDen b := by
    dsimp [γ]
    rw [pathCorrection_three]
    field_simp [(lt_of_lt_of_le zero_lt_one (binaryDen_ge_one hb)).ne']
    unfold binaryDen
    ring
  rw [he, hcc] at ht
  unfold binaryForcing
  rw [pow_add]
  linarith only [ht, show -pathDelta b * b^n * (b^2/binaryDen b) =
      -(pathDelta b/binaryDen b*(b^n*b^2)) by ring]

theorem freeBinary_forcing {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {i : ℕ} (hi : 3 ≤ i) :
    freeBinaryCoeff b i = freeBinaryCoeff b (i-1) + freeBinaryCoeff b (i-2) -
      binaryForcing b*b^(i-1) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n+3 := ⟨i-3, by omega⟩
  simpa only [show ∀ n : ℕ, n+3-1 = n+2 by intros; omega,
    show ∀ n : ℕ, n+3-2 = n+1 by intros; omega] using freeBinary_forcing_rec hb n

theorem binaryFib_three_halves (n : ℕ) :
    (3 : ℝ)/2 * binaryFib (n+2) ≤ binaryFib (n+3) := by
  have h : binaryFib n ≤ binaryFib (n+1) := by
    unfold binaryFib
    exact_mod_cast (Nat.fib_le_fib_succ (n := n))
  rw [show n+3 = (n+1)+2 by omega, binaryFib_add_two (n+1), binaryFib_add_two n]
  linarith only [h]

private theorem freeBinary_low_pos {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hlow : b ≤ 5/6) (n : ℕ) : 0 < freeBinaryCoeff b (n+2) := by
  have ht := pathRate_mono hb.1 hlow
  have hrate : pathRate b < 3/2 := ht.trans_lt (by norm_num [pathRate, VatterSigns.path])
  induction n with
  | zero => exact (by norm_num : (0 : ℝ) < 7/20).trans_le (freeBinaryCoeff_two_bound hb)
  | succ n ih =>
      have h := freeBinaryCoeff_step b (by omega : 0 < n+2)
      rw [show n+1+2 = n+2+1 by omega, h]
      have hd : 0 < binaryFib (n+4)-pathRate b*binaryFib (n+3) :=
        sub_pos.mpr ((mul_lt_mul_of_pos_right hrate (binaryFib_pos (by omega))).trans_le
          (binaryFib_three_halves (n+1)))
      exact add_pos_of_nonneg_of_pos (mul_nonneg hb.1 ih.le) hd

private theorem freeBinary_high_order {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hhigh : 5/6 ≤ b) :
    ∀ i ≥ 2, freeBinaryCoeff b i ≤ 0 → freeBinaryCoeff b (i+1) ≤ 0 := by
  by_contra! hfail
  let i := Nat.find hfail
  obtain ⟨hi, hnow, hnext⟩ := Nat.find_spec hfail
  change 2 ≤ i at hi
  change freeBinaryCoeff b i ≤ 0 at hnow
  change 0 < freeBinaryCoeff b (i+1) at hnext
  have hi4 : 4 ≤ i := by
    by_contra! ht
    rcases (show i = 2 ∨ i = 3 by omega) with he | he
    · rw [he] at hnow
      linarith only [hnow, freeBinaryCoeff_two_bound hb]
    · rw [he] at hnow
      linarith only [hnow, freeBinaryCoeff_three_bound hb]
  obtain ⟨n, he⟩ : ∃ n, i = n+4 := ⟨i-4, by omega⟩
  rw [he] at hnow hnext
  -- Express three consecutive forcing terms in units of x.
  let x := binaryForcing b * b^(n+2)
  have hc := binaryForcing_mem hb
  have hbpos : 0 < b := by linarith
  have hx : 0 < x := mul_pos hc.1 (pow_pos hbpos _)
  have hx1 : x ≤ 1 :=
    (mul_le_of_le_one_left (pow_nonneg hb.1 _) hc.2).trans (pow_le_one₀ hb.1 hb.2)
  have h3 := freeBinary_forcing_rec hb n
  have h4 := freeBinary_forcing_rec hb (n+1)
  have h5 := freeBinary_forcing_rec hb (n+2)
  rw [pow_succ b (n+2), ← mul_assoc] at h4
  rw [pow_succ b (n+3), pow_succ b (n+2), ← mul_assoc, ← mul_assoc] at h5
  change _ = _ - x at h3
  change _ = _ - x*b at h4
  change _ = _ - x*b*b at h5
  have hd : x*b - x*b*b ≤ x/6 := by
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hb.2),
      mul_nonneg (mul_pos hx hbpos).le (show 0 ≤ b-5/6 by linarith)]
  have he2 : 2*x/3 ≤ x*b*b := by
    have := mul_le_mul_of_nonneg_left (show 2/3 ≤ b^2 by nlinarith [sq_nonneg (b-5/6)]) hx.le
    linarith only [this]
  have hsmall : freeBinaryCoeff b (n+2) < x/6 := by
    linarith only [h4, h5, hnow, hnext, hd]
  have hlarge : 3*x/2 < freeBinaryCoeff b (n+1) := by
    linarith only [h3, h5, hnow, hnext, he2, hsmall]
  cases n with
  | zero => linarith only [hsmall, hx1, freeBinaryCoeff_two_bound hb]
  | succ k =>
      have h2 := freeBinary_forcing_rec hb k
      have hcost : binaryForcing b*b^(k+2) ≤ 6*x/5 := by
        dsimp [x]
        rw [pow_succ b (k+2)]
        have hh := mul_le_mul_of_nonneg_left hhigh
          (mul_nonneg hc.1.le (pow_nonneg hb.1 (k+2)))
        linarith only [hh]
      have hneg : freeBinaryCoeff b (k+1) < 0 := by
        linarith only [hsmall, hlarge, h2, hcost, hx]
      cases k with
      | zero => exact (freeBinaryCoeff_one_nonneg hb).not_gt hneg
      | succ k =>
          exact (Nat.find_min hfail (m := k+2) (by change k+2 < i; omega))
            ⟨by omega, hneg.le, by linarith only [hlarge, hx]⟩

/-- The unrestricted sequence passes the geometric test for the full pole path. -/
theorem freeBinary_smoothed_order {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ∀ i ≥ 2, freeBinaryCoeff b i ≤ 0 → freeBinaryCoeff b (i+1) ≤ 0 := by
  by_cases h : b ≤ 5/6
  · intro i hi hbad
    obtain ⟨n, rfl⟩ : ∃ n, i = n+2 := ⟨i-2, by omega⟩
    exact (not_le_of_gt (freeBinary_low_pos hb h n) hbad).elim
  · exact freeBinary_high_order hb (le_of_not_ge h)

/-- At a nonpositive free test the ordinary difference two ranks later is nonpositive. -/
theorem freeBinary_two_ahead_raw {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    {i : ℕ} (hi : 2 ≤ i) (h : freeBinaryCoeff b i ≤ 0) :
    binaryFib (i+3) ≤ pathRate b*binaryFib (i+2) := by
  have h1 := freeBinary_smoothed_order hb i hi h
  have h2 := freeBinary_forcing hb (i := i+2) (by omega)
  rw [show i+2-1 = i+1 by omega, show i+2-2 = i by omega] at h2
  have hg := mul_nonneg (binaryForcing_mem hb).1.le (pow_nonneg hb.1 (i+1))
  have h3 := mul_nonneg (sub_nonneg.mpr hb.2) (neg_nonneg.mpr h1)
  have hr := freeBinaryCoeff_step b (by omega : 0 < i+1)
  nlinarith only [h, h1, h2, hg, h3, hr]

private theorem leading_test_difference {H : Word} {q : ℕ} (hq : FirstDeficit H q) (b : ℝ) :
    Leading (freeBinarySeries b - filteredSeries b
      (pathRate b) (pathCorrection 3 b) (some H)) q := by
  have hbase : Leading (unrestrictedBinary - hostSeries H) q := by
    constructor
    · intro i hi
      rw [map_sub, coeff_unrestrictedBinary, coeff_hostSeries, hq.1 i hi, sub_self]
    · rw [map_sub, coeff_unrestrictedBinary, coeff_hostSeries]
      linarith only [hq.2]
  have hs : Leading (smoothFactor b (pathRate b)) 0 := ⟨fun i hi => by omega, by simp⟩
  have h := hs.mul hbase
  rw [zero_add] at h
  rw [freeBinarySeries, filteredSeries, optionSeries_some, ← mul_sub]
  simpa only [add_sub_add_right_eq_sub] using h

theorem actual_free_test_eq {H : Word} {q i : ℕ} (hq : FirstDeficit H q) (hi : i < q)
    (b : ℝ) : pathCoeff 3 b (some H) i = freeBinaryCoeff b i := by
  have h := (leading_test_difference hq b).1 i hi
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem actual_free_test_le_at_deficit {H : Word} {q : ℕ} (hq : FirstDeficit H q) (b : ℝ) :
    pathCoeff 3 b (some H) q ≤ freeBinaryCoeff b q := by
  have h := (leading_test_difference hq b).2
  rw [map_sub, sub_pos] at h
  exact h.le

end Vatter
