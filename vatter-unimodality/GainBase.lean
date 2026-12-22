module

public import SignChecks
public import Mathlib.Tactic.Linarith

/-! Continuum parameters and the finite bases for the gain sign argument. -/

@[expose] public section


namespace VatterGain

open VatterSigns

noncomputable section

/-- The two branches and the bounds of the gain test. The e-test is separate. -/
structure Domain (three : Bool) (p : GainParameters) : Prop where
  z_nonneg : 0 ≤ p.z
  z_le_one : p.z ≤ 1
  b_nonneg : 0 ≤ p.b
  b_le_z : p.b ≤ p.z
  b_bound : p.b ≤ if three then (2 / 3 : ℝ) else 1
  c_bound : p.c ≤ if three then (39 / 50 : ℝ) else 33 / 40
  branch : p.c = path p.z ∨ (p.z = 1 ∧ 13 / 20 ≤ p.c)

def gainLoad (three solo : Bool) (p : GainParameters) : ℝ :=
  (p.z - p.b) * (testRate three solo p - p.b)

def gapDenominator (p : GainParameters) (M : ℕ) : ℝ :=
  bracket p.z M - p.z ^ M + p.z * bracket p.z M

def rankOne (p : GainParameters) (M : ℕ) : ℝ :=
  p.z - p.c - p.z ^ M / bracket p.z M

abbrev baseIndex (three : Bool) : ℕ := if three then 3 else 4

/-- Group the checked finite bases, leaving the upper-branch paired E1 separate. -/
structure Bases (three solo : Bool) (p : GainParameters) : Prop where
  coeff : ∀ s, 1 ≤ s → s ≤ baseIndex three → 0 ≤ gainCoefficient three solo p s
  step : ∀ s, 1 ≤ s → s ≤ baseIndex three →
    accumulated three solo p (s - 1) ≤ accumulated three solo p s
  first : 0 ≤ accumulated three solo p 1
  next : three = false → gainCoefficient three solo p 4 ≤ gainCoefficient three solo p 5
  gapThree : 0 ≤ gainCoefficient three solo p (baseIndex three + 1) - 1 +
    gainLoad three solo p * (1 / 2 + 3 / 4 * p.b)
  gapTwo : let M := baseIndex three
    0 ≤ (gainCoefficient three solo p (M + 1) - 1) * gapDenominator p M +
      gainLoad three solo p * (bracket p.z M + p.b * (bracket p.z M + p.z ^ (M - 1)))
  gapTwoLarge : three = false →
    0 ≤ gainCoefficient three solo p 6 - 1 + gainLoad three solo p * (1 + p.b) / 2
  gapOneLarge : three = false →
    0 ≤ (gainCoefficient three solo p 7 - 1) * bracket p.z 6 +
      gainCoefficient three solo p 6 * ((p.z - p.c) * bracket p.z 6 - p.z ^ 6)

-- Collect the finite signs in a fixed order, once per ceiling range.
private theorem threeBases (solo : Bool) (region : GainRange) (x y : ℝ) :
    let ok := fun tag => 0 ≤ gainPolynomial true solo region tag x y
    ok (.coefficient 1) → ok (.coefficient 2) → ok (.coefficient 3) →
    ok (.increment 1) → ok (.increment 2) → ok (.increment 3) →
    ok .first → ok .gapAtLeastThree → ok .gapTwo →
      Bases true solo (parameters true region x y) := by
  intro ok c1 c2 c3 e1 e2 e3 first g3 g2
  refine ⟨?_, ?_, first, by simp, g3, g2, by simp, by simp⟩
  · intro s hs ht
    change s ≤ 3 at ht
    obtain rfl | rfl | rfl : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    · exact c1
    · exact c2
    · exact c3
  · intro s hs ht
    change s ≤ 3 at ht
    apply sub_nonneg.mp
    obtain rfl | rfl | rfl : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    · exact e1
    · exact e2
    · exact e3

private theorem largerBases (solo : Bool) (region : GainRange) (x y : ℝ) :
    let ok := fun tag => 0 ≤ gainPolynomial false solo region tag x y
    ok (.coefficient 1) → ok (.coefficient 2) → ok (.coefficient 3) → ok (.coefficient 4) →
    ok (.increment 1) → ok (.increment 2) → ok (.increment 3) → ok (.increment 4) →
    ok .first → ok .nextCoefficient → ok .gapAtLeastThree → ok .gapTwo →
    ok .gapTwoLarge → ok .gapOneLarge →
      Bases false solo (parameters false region x y) := by
  intro ok c1 c2 c3 c4 e1 e2 e3 e4 first next g3 g2 g2large g1
  refine ⟨?_, ?_, first, fun _ => sub_nonneg.mp next, g3, g2, fun _ => g2large, fun _ => g1⟩
  · intro s hs ht
    change s ≤ 4 at ht
    obtain rfl | rfl | rfl | rfl : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · intro s hs ht
    change s ≤ 4 at ht
    apply sub_nonneg.mp
    obtain rfl | rfl | rfl | rfl : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    · exact e1
    · exact e2
    · exact e3
    · exact e4

-- At z = 1 the paired E1 is e - (λ - R).
private theorem upperFirst {three : Bool} {x y : ℝ}
    (hcut : 1 + (parameters three .upper x y).c - testRate three false
      (parameters three .upper x y) ≤
      (parameters three .upper x y).z - (parameters three .upper x y).b) :
    0 ≤ gainPolynomial three false .upper .first x y := by
  cases three <;>
    norm_num [gainPolynomial, accumulated, gainCoefficient, parameters,
      initialSequence, prefixSum] at hcut ⊢ <;> linarith

private theorem checkedBases (three solo : Bool) (region : GainRange)
    (x y : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hcut : 1 + (parameters three region x y).c - testRate three solo
      (parameters three region x y) ≤
      (parameters three region x y).z - (parameters three region x y).b) :
    Bases three solo (parameters three region x y) := by
  cases three
  · -- The larger-ceiling .middle branch is definitionally the .lower branch.
    have lower : Bases false solo (parameters false .lower x y) := by
      cases solo
      · exact largerBases false .lower x y
          (larger_paired_lower_c_1 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_c_2 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_c_3 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_c_4 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_e_difference_4 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_first x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_next_coefficient x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_gap_two x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_gap_two_large x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_lower_gap_one_large x y hx₀ hx₁ hy₀ hy₁)
      · exact largerBases true .lower x y
          (larger_solo_lower_c_1 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_c_2 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_c_3 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_c_4 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_e_difference_4 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_first x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_next_coefficient x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_gap_two x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_gap_two_large x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_lower_gap_one_large x y hx₀ hx₁ hy₀ hy₁)
    cases region with
    | lower | middle => exact lower
    | upper =>
      cases solo
      · exact largerBases false .upper x y
          (larger_paired_upper_c_1 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_c_2 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_c_3 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_c_4 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_e_difference_4 x y hx₀ hx₁ hy₀ hy₁)
          (upperFirst hcut)
          (larger_paired_upper_next_coefficient x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_gap_two x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_gap_two_large x y hx₀ hx₁ hy₀ hy₁)
          (larger_paired_upper_gap_one_large x y hx₀ hx₁ hy₀ hy₁)
      · exact largerBases true .upper x y
          (larger_solo_upper_c_1 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_c_2 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_c_3 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_c_4 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_e_difference_4 x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_first x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_next_coefficient x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_gap_two x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_gap_two_large x y hx₀ hx₁ hy₀ hy₁)
          (larger_solo_upper_gap_one_large x y hx₀ hx₁ hy₀ hy₁)
  · cases solo <;> cases region
    · exact threeBases false .lower x y
        (three_paired_lower_c_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_lower_c_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_lower_c_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_lower_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_lower_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_lower_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_lower_first x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_lower_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_lower_gap_two x y hx₀ hx₁ hy₀ hy₁)
    · exact threeBases false .middle x y
        (three_paired_middle_c_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_middle_c_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_middle_c_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_middle_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_middle_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_middle_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_middle_first x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_middle_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_middle_gap_two x y hx₀ hx₁ hy₀ hy₁)
    · exact threeBases false .upper x y
        (three_paired_upper_c_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_upper_c_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_upper_c_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_upper_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_upper_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_upper_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
        (upperFirst hcut)
        (three_paired_upper_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
        (three_paired_upper_gap_two x y hx₀ hx₁ hy₀ hy₁)
    · exact threeBases true .lower x y
        (three_solo_lower_c_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_lower_c_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_lower_c_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_lower_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_lower_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_lower_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_lower_first x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_lower_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_lower_gap_two x y hx₀ hx₁ hy₀ hy₁)
    · exact threeBases true .middle x y
        (three_solo_middle_c_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_middle_c_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_middle_c_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_middle_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_middle_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_middle_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_middle_first x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_middle_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_middle_gap_two x y hx₀ hx₁ hy₀ hy₁)
    · exact threeBases true .upper x y
        (three_solo_upper_c_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_upper_c_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_upper_c_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_upper_e_difference_1 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_upper_e_difference_2 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_upper_e_difference_3 x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_upper_first x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_upper_gap_at_least_three x y hx₀ hx₁ hy₀ hy₁)
        (three_solo_upper_gap_two x y hx₀ hx₁ hy₀ hy₁)

private theorem cover {three : Bool} {p : GainParameters} (h : Domain three p) :
    ∃ region x y, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      p = parameters three region x y := by
  obtain ⟨z, b, c⟩ := p
  obtain ⟨hz₀, hz₁, hb₀, hbz, hb, hc, hbranch⟩ := h
  change 0 ≤ z at hz₀
  change z ≤ 1 at hz₁
  change 0 ≤ b at hb₀
  change b ≤ z at hbz
  rcases hbranch with hcurve | ⟨hz, hcmin⟩
  · change c = path z at hcurve
    subst c
    cases three
    · by_cases h0 : z = 0
      · have hbz0 : b = 0 := by linarith
        subst z
        subst b
        exact ⟨.lower, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          by simp [parameters]⟩
      · have hpos : 0 < z := lt_of_le_of_ne hz₀ (Ne.symm h0)
        refine ⟨.lower, z, b / z, hz₀, hz₁, div_nonneg hb₀ hz₀,
          (div_le_iff₀ hpos).2 (by simpa using hbz), ?_⟩
        simp [parameters, mul_div_cancel₀ _ h0]
    · change b ≤ (2 / 3 : ℝ) at hb
      by_cases hsmall : z ≤ 2 / 3
      · by_cases h0 : z = 0
        · have hbz0 : b = 0 := by linarith
          subst z
          subst b
          exact ⟨.lower, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            by simp [parameters]⟩
        · have hpos : 0 < z := lt_of_le_of_ne hz₀ (Ne.symm h0)
          refine ⟨.lower, 3 * z / 2, b / z, by linarith, by linarith,
            div_nonneg hb₀ hz₀, (div_le_iff₀ hpos).2 (by simpa using hbz), ?_⟩
          have he : (2 / 3 : ℝ) * (3 * z / 2) = z := by ring
          simp [parameters, he, mul_div_cancel₀ _ h0]
      · refine ⟨.middle, 3 * z - 2, 3 * b / 2, by linarith, by linarith,
          by linarith, by linarith, ?_⟩
        have he : (2 / 3 : ℝ) + 1 / 3 * (3 * z - 2) = z := by ring
        have he' : (2 / 3 : ℝ) * (3 * b / 2) = b := by ring
        change (⟨z, b, path z⟩ : GainParameters) =
          ⟨_, _, path ((2 / 3 : ℝ) + 1 / 3 * (3 * z - 2))⟩
        rw [he, he']
  · change z = 1 at hz
    change 13 / 20 ≤ c at hcmin
    subst z
    cases three
    · change c ≤ (33 / 40 : ℝ) at hc
      refine ⟨.upper, (c - 13 / 20) * 40 / 7, b, by linarith, by linarith,
        hb₀, hbz, ?_⟩
      have he : (13 / 20 : ℝ) + 7 / 40 * ((c - 13 / 20) * 40 / 7) = c := by ring
      change (⟨1, b, c⟩ : GainParameters) = ⟨1, b, _⟩
      rw [he]
    · change b ≤ (2 / 3 : ℝ) at hb
      change c ≤ (39 / 50 : ℝ) at hc
      refine ⟨.upper, (c - 13 / 20) * 100 / 13, 3 * b / 2, by linarith,
        by linarith, by linarith, by linarith, ?_⟩
      have he : (13 / 20 : ℝ) + 13 / 100 * ((c - 13 / 20) * 100 / 13) = c := by ring
      have he' : (2 / 3 : ℝ) * (3 * b / 2) = b := by ring
      change (⟨1, b, c⟩ : GainParameters) = ⟨1, _, _⟩
      rw [he, he']

/-- The polynomial tests cover the full real parameter domain. -/
theorem bases {three solo : Bool} {p : GainParameters} (h : Domain three p)
    (hcut : 1 + p.c - testRate three solo p ≤ p.z - p.b) : Bases three solo p := by
  obtain ⟨region, x, y, hx₀, hx₁, hy₀, hy₁, rfl⟩ := cover h
  exact checkedBases three solo region x y hx₀ hx₁ hy₀ hy₁ hcut

end

end VatterGain

#print axioms VatterGain.bases
