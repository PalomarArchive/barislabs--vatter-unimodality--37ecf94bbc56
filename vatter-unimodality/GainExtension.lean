module

public import GainBase
public import Mathlib.Tactic.FieldSimp

/-! The recurrence and geometric-window bounds extend the finite gain signs. -/

@[expose] public section


namespace VatterGain

open VatterSigns
open scoped BigOperators

noncomputable section

private theorem path_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ path z := by
  unfold path
  positivity

private theorem nonnegative_rate {three : Bool} {p : GainParameters}
    (h : Domain three p) : 0 ≤ 1 + p.c := by
  rcases h.branch with hcurve | ⟨_, hc⟩
  · rw [hcurve]
    have := path_nonneg h.z_nonneg
    linarith
  · linarith

private theorem coefficient_at (three solo : Bool) (p : GainParameters) (n : ℕ) :
    let l := 1 + p.c
    let r := testRate three solo p
    let t := 1 + path p.b
    let e := p.z - p.b
    gainCoefficient three solo p (n + 4) =
      1 + (l - r - e) * initialSequence l (n + 3) +
      e * (r - p.b) * (initialSequence l (n + 2) + p.b * initialSequence l (n + 1)) +
      (if solo then 2 else 0) *
        ((l - t - e) * l ^ (n + 3) +
          e * (t - p.b) * (l ^ (n + 2) + p.b * l ^ (n + 1) + p.b ^ 2 * l ^ n)) := by
  dsimp only [gainCoefficient]
  rw [min_eq_right (by omega : 3 ≤ n + 4), min_eq_right (by omega : 4 ≤ n + 4)]
  norm_num [prefixSum]

/-- After C4 the successive coefficient differences form a geometric sequence. -/
theorem coefficient_difference (three solo : Bool) (p : GainParameters) (n : ℕ) :
    gainCoefficient three solo p (n + 6) - gainCoefficient three solo p (n + 5) =
      (1 + p.c) * (gainCoefficient three solo p (n + 5) -
        gainCoefficient three solo p (n + 4)) := by
  rw [coefficient_at three solo p (n + 2), coefficient_at three solo p (n + 1),
    coefficient_at three solo p n]
  simp only [initialSequence, pow_succ]
  ring

private theorem later_coefficients {solo : Bool} {p : GainParameters}
    (h : Domain false p) (b : Bases false solo p) :
    Monotone (fun n => gainCoefficient false solo p (n + 4)) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact b.next rfl
  | succ n ih =>
    apply sub_nonneg.mp
    change 0 ≤ gainCoefficient false solo p (n + 6) - gainCoefficient false solo p (n + 5)
    rw [coefficient_difference]
    exact mul_nonneg (nonnegative_rate h) (sub_nonneg.mpr ih)

private theorem accumulated_step {three solo : Bool} {p : GainParameters} (n : ℕ) :
    accumulated three solo p (n + 2) - accumulated three solo p (n + 1) =
      p.z * (accumulated three solo p (n + 1) - accumulated three solo p n) +
      (gainCoefficient three solo p (n + 2) - gainCoefficient three solo p (n + 1)) := by
  have h₁ : accumulated three solo p (n + 1) =
      p.z * accumulated three solo p n + gainCoefficient three solo p (n + 1) := rfl
  have h₂ : accumulated three solo p (n + 2) =
      p.z * accumulated three solo p (n + 1) + gainCoefficient three solo p (n + 2) := rfl
  rw [h₂, h₁]
  ring

private theorem later_steps {solo : Bool} {p : GainParameters}
    (h : Domain false p) (b : Bases false solo p) (n : ℕ) :
    accumulated false solo p (n + 3) ≤ accumulated false solo p (n + 4) := by
  induction n with
  | zero => exact b.step 4 (by decide) (by decide)
  | succ n ih =>
    apply sub_nonneg.mp
    change 0 ≤ accumulated false solo p (n + 5) - accumulated false solo p (n + 4)
    rw [accumulated_step (n + 3)]
    exact add_nonneg (mul_nonneg h.z_nonneg (sub_nonneg.mpr ih))
      (sub_nonneg.mpr (later_coefficients h b (Nat.le_succ n)))

/-- All in-range coefficients and accumulated steps, as in Section 7.4(i). -/
theorem coefficient_and_steps {M : ℕ} {solo : Bool} {p : GainParameters}
    (h : Domain (M == 3) p)
    (hcut : 1 + p.c - testRate (M == 3) solo p ≤ p.z - p.b)
    (hM : 3 ≤ M) :
    (0 ≤ accumulated (M == 3) solo p 1) ∧
    ∀ s, 1 ≤ s → s ≤ M →
      0 ≤ gainCoefficient (M == 3) solo p s ∧
      accumulated (M == 3) solo p (s - 1) ≤ accumulated (M == 3) solo p s := by
  by_cases he : M = 3
  · subst M
    have b := bases h hcut
    exact ⟨b.first, fun s hs ht => ⟨b.coeff s hs ht, b.step s hs ht⟩⟩
  · have hf : (M == 3) = false := by simp [he]
    rw [hf] at h hcut ⊢
    have b := bases h hcut
    refine ⟨b.first, fun s hs _ => ?_⟩
    by_cases hsmall : s ≤ 4
    · exact ⟨b.coeff s hs hsmall, b.step s hs hsmall⟩
    · let n := s - 4
      have hn : n + 4 = s := by dsimp [n]; omega
      refine ⟨?_, ?_⟩
      · have hk := later_coefficients h b (Nat.zero_le n)
        dsimp only at hk
        rw [hn] at hk
        exact (b.coeff 4 (by decide) (by decide)).trans hk
      · have hk := later_steps h b n
        rwa [hn, show n + 3 = s - 1 by omega] at hk

/-- Once E1 is nonnegative, the increasing accumulated coefficients stay nonnegative. -/
theorem accumulated_nonnegative {M s : ℕ} {solo : Bool} {p : GainParameters}
    (h : Domain (M == 3) p)
    (hcut : 1 + p.c - testRate (M == 3) solo p ≤ p.z - p.b)
    (hM : 3 ≤ M) (hs : 1 ≤ s) (hsM : s ≤ M) :
    0 ≤ accumulated (M == 3) solo p s := by
  obtain ⟨first, steps⟩ := coefficient_and_steps h hcut hM
  induction s with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact first
    · exact (ih (by omega) (by omega)).trans (by simpa using (steps (n + 1) hs hsM).2)

/-- The band argument can retain C_M even when its endpoint coefficient is E_M. -/
theorem accumulated_ge_coefficient {M s : ℕ} {solo : Bool} {p : GainParameters}
    (h : Domain (M == 3) p)
    (hcut : 1 + p.c - testRate (M == 3) solo p ≤ p.z - p.b)
    (hM : 3 ≤ M) (hs : 2 ≤ s) (hsM : s ≤ M) :
    gainCoefficient (M == 3) solo p s ≤ accumulated (M == 3) solo p s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [accumulated]
  exact le_add_of_nonneg_left
    (mul_nonneg h.z_nonneg (accumulated_nonnegative h hcut hM (by omega) (by omega)))

private theorem bracket_sum (z : ℝ) (M : ℕ) :
    bracket z M = ∑ i ∈ Finset.range M, z ^ i := by
  induction M with
  | zero => simp [bracket, prefixSum]
  | succ M ih => simp only [bracket, prefixSum, Finset.sum_range_succ] at ih ⊢; rw [ih]

private theorem bracket_succ (z : ℝ) (M : ℕ) :
    bracket z (M + 1) = bracket z M + z ^ M := rfl

private theorem bracket_monotone {z : ℝ} (hz : 0 ≤ z) : Monotone (bracket z) :=
  monotone_nat_of_le_succ fun n => by
    rw [bracket_succ]
    exact le_add_of_nonneg_right (pow_nonneg hz _)

private theorem bracket_one_le {z : ℝ} (hz : 0 ≤ z) {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ bracket z M := by
  simpa [bracket, prefixSum] using bracket_monotone hz hM

private theorem bracket_denominator_pos {p : GainParameters} (hz : 0 ≤ p.z)
    {M : ℕ} (hM : 1 ≤ M) : 0 < gapDenominator p M := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM)
  have he : p.z * bracket p.z (n + 1) - p.z ^ (n + 1) = p.z * bracket p.z n := by
    rw [bracket_succ, pow_succ]
    ring
  have hbase := bracket_one_le hz hM
  have hpos : 0 ≤ p.z * bracket p.z n := by
    apply mul_nonneg hz
    simpa [bracket, prefixSum] using bracket_monotone hz (Nat.zero_le n)
  change 0 < bracket p.z (n + 1) - p.z ^ (n + 1) + p.z * bracket p.z (n + 1)
  change 1 ≤ bracket p.z (n + 1) at hbase
  linarith

/-- The normalised rank-one contribution increases with the ceiling. -/
theorem rankOne_monotone {three : Bool} {p : GainParameters} (h : Domain three p) :
    MonotoneOn (rankOne p) (Set.Ici 1) := by
  intro m hm n hn hmn
  have hm' : 1 ≤ m := hm
  have hn' : 1 ≤ n := hn
  have hmpos : 0 < bracket p.z m := zero_lt_one.trans_le (bracket_one_le h.z_nonneg hm')
  have hnpos : 0 < bracket p.z n := zero_lt_one.trans_le (bracket_one_le h.z_nonneg hn')
  have hpow := pow_le_pow_of_le_one h.z_nonneg h.z_le_one hmn
  have hbr := bracket_monotone h.z_nonneg hmn
  unfold rankOne
  apply sub_le_sub_left
  apply (div_le_div_iff₀ hnpos hmpos).2
  exact (mul_le_mul_of_nonneg_right hpow hmpos.le).trans
    (mul_le_mul_of_nonneg_left hbr (pow_nonneg h.z_nonneg _))

/-- The normalised rank-one contribution is nonnegative from ceiling six. -/
theorem rankOne_nonneg {p : GainParameters} (h : Domain false p) {M : ℕ}
    (hM : 6 ≤ M) : 0 ≤ rankOne p M := by
  have hz := h.z_nonneg
  have hw : (M : ℝ) * p.z ^ (M - 1) ≤ bracket p.z M := by
    rw [bracket_sum]
    calc
      (M : ℝ) * p.z ^ (M - 1) =
          ∑ _ ∈ Finset.range M, p.z ^ (M - 1) := by
        simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one hz h.z_le_one (by have := Finset.mem_range.mp hi; omega)
  have h6 : (6 : ℝ) ≤ M := by exact_mod_cast hM
  have h6w := (mul_le_mul_of_nonneg_right h6 (pow_nonneg hz (M - 1))).trans hw
  have hmul := mul_le_mul_of_nonneg_left h6w hz
  have hpow : p.z ^ M = p.z ^ (M - 1) * p.z := by
    conv_lhs => rw [show M = M - 1 + 1 by omega, pow_succ]
  have hdiv : p.z ^ M / bracket p.z M ≤ p.z / 6 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le (bracket_one_le hz (by omega)))).2
    rw [hpow]
    nlinarith only [hmul]
  rcases h.branch with he | ⟨he, _⟩
  · have hzs := mul_le_mul_of_nonneg_left h.z_le_one hz
    unfold rankOne
    rw [he, path]
    nlinarith only [hz, hzs, hdiv]
  · have hc : p.c ≤ (33 / 40 : ℝ) := h.c_bound
    unfold rankOne
    linarith

def gainTail (three solo : Bool) (p : GainParameters) (M g : ℕ) : ℝ :=
  let L := gainLoad three solo p
  let S := bracket p.z M
  gainCoefficient three solo p (M + 1) - 1 +
    if g ≥ 3 then L * (1 / 2 + 3 / 4 * p.b)
    else if g = 2 then
      if M ≤ 4 then L * (S / gapDenominator p M +
        p.b * ((S + p.z ^ (M - 1)) / gapDenominator p M))
      else L * (1 / 2 + p.b / 2)
    else 0

private theorem divide_gap {a l s b p d : ℝ} (hd : 0 < d)
    (h : 0 ≤ a * d + l * (s + b * (s + p))) :
    0 ≤ a + l * (s / d + b * ((s + p) / d)) := by
  have he : (a * d + l * (s + b * (s + p))) / d = a + l * (s / d + b * ((s + p) / d)) := by
    field_simp [ne_of_gt hd]
  rw [← he]
  exact div_nonneg h hd.le

/-- The remaining N_M coefficients for every ceiling, Section 7.4(ii). -/
theorem gainTail_nonneg {M g : ℕ} {solo : Bool} {p : GainParameters}
    (h : Domain (M == 3) p)
    (hcut : 1 + p.c - testRate (M == 3) solo p ≤ p.z - p.b)
    (hM : 3 ≤ M) (hg : 2 ≤ g) : 0 ≤ gainTail (M == 3) solo p M g := by
  by_cases he : M = 3
  · subst M
    have b := bases h hcut
    by_cases hh : 3 ≤ g
    · simpa [gainTail, hh, baseIndex] using b.gapThree
    · have htwo : g = 2 := by omega
      subst g
      have hd := bracket_denominator_pos h.z_nonneg (M := 3) (by decide)
      have hh := b.gapTwo
      norm_num [baseIndex] at hh
      simpa [gainTail] using divide_gap hd hh
  · have hf : (M == 3) = false := by simp [he]
    rw [hf] at h hcut ⊢
    have b := bases h hcut
    have hm : 4 ≤ M := by omega
    by_cases hh : 3 ≤ g
    · have hcmp := later_coefficients h b (show 1 ≤ M + 1 - 4 by omega)
      have heq : M + 1 - 4 + 4 = M + 1 := by omega
      dsimp only at hcmp
      rw [heq] at hcmp
      have hbase := b.gapThree
      simp only [baseIndex, Bool.false_eq_true, ite_false] at hbase
      simp only [gainTail, ite_eq_left hh]
      linarith
    · have htwo : g = 2 := by omega
      subst g
      by_cases hsmall : M ≤ 4
      · have heq : M = 4 := by omega
        subst M
        have hd := bracket_denominator_pos h.z_nonneg (M := 4) (by decide)
        have hh := b.gapTwo
        norm_num [baseIndex] at hh
        simpa [gainTail] using divide_gap hd hh
      · have hcmp := later_coefficients h b (show 2 ≤ M + 1 - 4 by omega)
        have heq : M + 1 - 4 + 4 = M + 1 := by omega
        dsimp only at hcmp
        rw [heq] at hcmp
        have hbase := b.gapTwoLarge rfl
        simp only [gainTail, show ¬3 ≤ (2 : ℕ) by decide, ite_false, ite_true, hsmall]
        linarith

/-- The corrected gap-one inequality for every ceiling at least six. -/
theorem gainTail_gapOne {M : ℕ} {solo : Bool} {p : GainParameters}
    (h : Domain false p) (hcut : 1 + p.c - testRate false solo p ≤ p.z - p.b)
    (hM : 6 ≤ M) :
    0 ≤ gainTail false solo p M 1 + gainCoefficient false solo p M * rankOne p M := by
  have b := bases h hcut
  have hd : 0 < bracket p.z 6 :=
    zero_lt_one.trans_le (bracket_one_le h.z_nonneg (by decide))
  have hbase : 0 ≤ gainCoefficient false solo p 7 - 1 +
      gainCoefficient false solo p 6 * rankOne p 6 := by
    apply (le_of_mul_le_mul_right ?_ hd)
    simp only [zero_mul, add_mul, mul_assoc]
    have he : rankOne p 6 * bracket p.z 6 = (p.z - p.c) * bracket p.z 6 - p.z ^ 6 := by
      unfold rankOne
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hd)]
    rw [he]
    exact b.gapOneLarge rfl
  have he : M - 4 + 4 = M := by omega
  have he' : M + 1 - 4 + 4 = M + 1 := by omega
  have hcmp := later_coefficients h b (show 2 ≤ M - 4 by omega)
  have hcmp' := later_coefficients h b (show 3 ≤ M + 1 - 4 by omega)
  dsimp only at hcmp hcmp'
  rw [he] at hcmp
  rw [he'] at hcmp'
  have hc6 : 0 ≤ gainCoefficient false solo p 6 :=
    (b.coeff 4 (by decide) (by decide)).trans (later_coefficients h b (show 0 ≤ 2 by decide))
  have hr6 := rankOne_nonneg h (M := 6) (by decide)
  have hr := rankOne_monotone h (show 6 ∈ Set.Ici 1 by decide)
    (show M ∈ Set.Ici 1 by change 1 ≤ M; omega) hM
  have hprod := mul_le_mul hcmp hr hr6 (hc6.trans hcmp)
  simp only [gainTail, show ¬3 ≤ (1 : ℕ) by decide, show (1 : ℕ) ≠ 2 by decide,
    ite_false, add_zero]
  linarith

end

end VatterGain

#print axioms VatterGain.coefficient_difference
#print axioms VatterGain.coefficient_and_steps
#print axioms VatterGain.accumulated_nonnegative
#print axioms VatterGain.accumulated_ge_coefficient
#print axioms VatterGain.rankOne_monotone
#print axioms VatterGain.rankOne_nonneg
#print axioms VatterGain.gainTail_nonneg
#print axioms VatterGain.gainTail_gapOne
