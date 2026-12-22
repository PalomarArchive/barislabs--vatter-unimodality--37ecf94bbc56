module

public import BinaryGaps
public import Mathlib.Data.Int.Fib.Lemmas

/-!
# First binary deficit and Cassini's comparison

The order of the product of the gap gains gives the first missing rank.
Multiplication by the unrestricted binary series preserves that order.
-/

@[expose] public section


namespace Vatter

open PowerSeries

/-- The first positive coefficient, with all earlier coefficients zero. -/
def Leading (S : PowerSeries ℝ) (q : ℕ) : Prop :=
  (∀ i < q, coeff i S = 0) ∧ 0 < coeff q S

theorem Leading.mul {F G : PowerSeries ℝ} {a b : ℕ}
    (hF : Leading F a) (hG : Leading G b) : Leading (F * G) (a+b) := by
  constructor
  · intro j hj
    rw [coeff_mul_range]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : i < a
    · rw [hF.1 i h, zero_mul]
    · rw [hG.1 (j-i) (by omega), mul_zero]
  · rw [coeff_mul_range, Finset.sum_eq_single a]
    · rw [Nat.add_sub_cancel_left]
      exact mul_pos hF.2 hG.2
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      by_cases h : i < a
      · rw [hF.1 i h, zero_mul]
      · rw [hG.1 (a+b-i) (by omega), mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim

theorem Leading.unique {S : PowerSeries ℝ} {a b : ℕ}
    (ha : Leading S a) (hb : Leading S b) : a = b := by
  apply le_antisymm
  · by_contra! h
    exact hb.2.ne' (ha.1 b h)
  · by_contra! h
    exact ha.2.ne' (hb.1 a h)

/-- The degree of the leading gain of a unit gap. -/
def unitGapOrder (g : ℕ) : ℕ := if g = 0 then 1 else 2

/-- Order of the product of the gap gains. -/
def gapOrder (gs : List ℕ) : ℕ := (gs.map unitGapOrder).sum

theorem gap_order_perm {gs ls : List ℕ} (h : gs.Perm ls) : gapOrder gs = gapOrder ls :=
  (h.map unitGapOrder).sum_eq

theorem leading_unitGain (g : ℕ) : Leading (gain 2 (unitHost g)) (unitGapOrder g) := by
  rw [gain_unit_two]
  cases g with
  | zero =>
      constructor
      · intro i hi
        have : i = 0 := by simp [unitGapOrder] at hi; omega
        subst i
        simp
      · simp [unitGapOrder, coeff_X_pow_mul']
  | succ g =>
      constructor
      · intro i hi
        have hi' : i < 2 := by simpa [unitGapOrder] using hi
        simp [coeff_X_pow, coeff_X_pow_mul', show i ≠ g+1+1 by omega, show ¬2 ≤ i by omega]
      · simp only [unitGapOrder, Nat.succ_ne_zero, ite_false, map_add, coeff_X_pow,
          coeff_X_pow_mul', le_refl, ite_eq_left, Nat.sub_self, coeff_intervalSeries]
        split_ifs <;> (first | omega | norm_num)

theorem leading_gapGain (gs : List ℕ) (h : gs ≠ []) :
    Leading (gain 2 (gapHost gs)) (gapOrder gs) := by
  rw [gap_gain_product gs h]
  clear h
  induction gs with
  | nil =>
      refine ⟨fun i hi => by simp [gapOrder] at hi, by simp [gapOrder]⟩
  | cons g gs ih => exact (leading_unitGain g).mul ih

theorem leading_binary_join {H : Word} {s : ℕ} (hH : IsBinary H)
    (hLead : Leading (gain 2 H) s) (g : ℕ) :
    Leading (gain 2 (H ++ 2 :: unitHost g)) (s+unitGapOrder g) := by
  rw [gain_product 2 _ _ hH.bounded (unitHost_binary g).bounded]
  exact hLead.mul (leading_unitGain g)

/-- Fibonacci numbers as real coefficients. -/
def binaryFib (n : ℕ) : ℝ := (Nat.fib n : ℝ)

@[simp] theorem binaryFib_zero : binaryFib 0 = 0 := by simp [binaryFib]
@[simp] theorem binaryFib_one : binaryFib 1 = 1 := by simp [binaryFib]
@[simp] theorem binaryFib_two : binaryFib 2 = 1 := by simp [binaryFib]

theorem binaryFib_add_two (n : ℕ) :
    binaryFib (n+2) = binaryFib n + binaryFib (n+1) := by
  simp [binaryFib, Nat.fib_add_two]

theorem binaryFib_pos {n : ℕ} (h : 0 < n) : 0 < binaryFib n := by
  unfold binaryFib
  exact_mod_cast Nat.fib_pos.mpr h

theorem one_le_binaryFib {n : ℕ} (h : 0 < n) : 1 ≤ binaryFib n := by
  unfold binaryFib
  exact_mod_cast Nat.fib_pos.mpr h

/-- The unrestricted binary enumerator, with the Fibonacci coefficient in each degree. -/
noncomputable def unrestrictedBinary : PowerSeries ℝ := mk fun n => binaryFib (n+1)

@[simp] theorem coeff_unrestrictedBinary (n : ℕ) :
    coeff n unrestrictedBinary = binaryFib (n+1) := coeff_mk _ _

theorem unrestrictedBinary_inv :
    (1 - X - (X : PowerSeries ℝ)^2) * unrestrictedBinary = 1 := by
  ext i
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_one]
  have h (j : ℕ) : coeff j (X * unrestrictedBinary) =
      if 1 ≤ j then coeff (j-1) unrestrictedBinary else 0 := by
    simpa only [pow_one] using coeff_X_pow_mul' unrestrictedBinary 1 j
  rw [h, coeff_X_pow_mul']
  cases i with
  | zero => norm_num
  | succ i =>
      cases i with
      | zero => norm_num
      | succ i =>
          simp only [Nat.succ_ne_zero, ite_false, ite_eq_left (by omega : 1 ≤ i+1+1),
            ite_eq_left (by omega : 2 ≤ i+1+1), coeff_unrestrictedBinary]
          rw [show i+1+1+1 = (i+1)+2 by omega, show i+1+1-1+1 = i+1+1 by omega,
            show i+1+1-2+1 = i+1 by omega, binaryFib_add_two]
          ring

/-- The series of missing words is the product of the unrestricted series and the gain. -/
theorem binary_difference (H : Word) :
    unrestrictedBinary - hostSeries H = unrestrictedBinary * gain 2 H := by
  have h : unrestrictedBinary * kernel 2 = -1 := by
    have h' : kernel 2 = -(1 - X - (X : PowerSeries ℝ)^2) := by rw [kernel_two]; ring
    rw [h', mul_neg, mul_comm unrestrictedBinary, unrestrictedBinary_inv]
  rw [gain, mul_add, mul_one, ← mul_assoc, h]
  ring

/-- Exact Fibonacci counts through q − 1 and a loss of at least one at q. -/
def FirstDeficit (H : Word) (q : ℕ) : Prop :=
  (∀ i < q, profile (some H) i = binaryFib (i+1)) ∧
    profile (some H) q + 1 ≤ binaryFib (q+1)

theorem firstDeficit_of_leading {H : Word} {q : ℕ} (h : Leading (gain 2 H) q) :
    FirstDeficit H q := by
  have ho : Leading unrestrictedBinary 0 :=
    ⟨fun i hi => by omega, by simp⟩
  have hl := ho.mul h
  rw [zero_add, ← binary_difference] at hl
  constructor
  · intro i hi
    have hz := hl.1 i hi
    simp only [map_sub, coeff_unrestrictedBinary, coeff_hostSeries, sub_eq_zero] at hz
    exact hz.symm
  · have hh := hl.2
    simp only [map_sub, coeff_unrestrictedBinary, coeff_hostSeries, sub_pos] at hh
    rw [profile_eq_card] at hh ⊢
    unfold binaryFib at hh ⊢
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hh :
      (wordsOfWeight H q).card < Nat.fib (q+1))

theorem gap_firstDeficit (gs : List ℕ) (h : gs ≠ []) :
    FirstDeficit (gapHost gs) (gapOrder gs) := firstDeficit_of_leading (leading_gapGain gs h)

theorem firstDeficit_unique {H : Word} {q s : ℕ}
    (hq : FirstDeficit H q) (hs : FirstDeficit H s) : q = s := by
  rcases lt_trichotomy q s with h | h | h
  · linarith [hq.2, hs.1 q h]
  · exact h
  · linarith [hs.2, hq.1 s h]

theorem exists_firstDeficit (H : Word) (h : IsBinary H) : ∃ q, FirstDeficit H q := by
  obtain ⟨gs, hg, rfl⟩ := exists_gapHost H h
  exact ⟨gapOrder gs, gap_firstDeficit gs hg⟩

/-- The first deficit is exactly the leading degree of the binary gain. -/
theorem firstDeficit_iff_leading {H : Word} (hH : IsBinary H) (q : ℕ) :
    FirstDeficit H q ↔ Leading (gain 2 H) q := by
  refine ⟨?_, firstDeficit_of_leading⟩
  intro hq
  obtain ⟨gs, hg, rfl⟩ := exists_gapHost H hH
  rw [firstDeficit_unique hq (gap_firstDeficit gs hg)]
  exact leading_gapGain gs hg

theorem firstDeficit_ge_one {H : Word} {q : ℕ} (h : FirstDeficit H q) : 1 ≤ q := by
  by_contra! hh
  have : q = 0 := by omega
  subst q
  have ht := h.2
  norm_num at ht

theorem firstDeficit_ge_two {H : Word} {q : ℕ} (h : FirstDeficit H q) (hH : 0 < H.sum) :
    2 ≤ q := by
  by_contra! hh
  have : q = 1 := by have := firstDeficit_ge_one h; omega
  subst q
  have hh := h.2
  norm_num [profile_one hH] at hh

theorem binaryFib_cassini (n : ℕ) :
    binaryFib (n+2) * binaryFib n - binaryFib (n+1)^2 = (-1 : ℝ)^(n+1) := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((n+1 : ℕ) : ℤ)
  rw [show ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
    show ((n+1 : ℕ) : ℤ) + 1 = ((n+2 : ℕ) : ℤ) by push_cast; ring] at h
  simp only [Int.fib_natCast, Int.natAbs_natCast] at h
  unfold binaryFib
  exact_mod_cast h

private theorem cassini_abs (n : ℕ) :
    |binaryFib (n+2) * binaryFib n - binaryFib (n+1)^2| ≤ 1 := by
  rw [binaryFib_cassini, abs_pow, abs_neg, abs_one, one_pow]

/-- Both boundary ratio comparisons in (A.1). -/
theorem binary_deficit_cassini (q : ℕ) (hq : 2 ≤ q) :
    (binaryFib (q+1)-1) / binaryFib q ≤ binaryFib q / binaryFib (q-1) ∧
    (binaryFib (q+1)-1) / binaryFib q ≤ binaryFib (q+2) / binaryFib (q+1) := by
  constructor
  · apply (div_le_div_iff₀ (binaryFib_pos (by omega)) (binaryFib_pos (by omega))).mpr
    have h := (abs_le.mp (cassini_abs (q-1))).2
    rw [show q-1+2 = q+1 by omega, show q-1+1 = q by omega] at h
    nlinarith only [h, one_le_binaryFib (show 0 < q-1 by omega)]
  · apply (div_le_div_iff₀ (binaryFib_pos (by omega)) (binaryFib_pos (by omega))).mpr
    have h := (abs_le.mp (cassini_abs q)).1
    nlinarith only [h, one_le_binaryFib (show 0 < q+1 by omega)]

end Vatter
