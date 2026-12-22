module

public import FilterSplit

/-! Positive parts of the smoothed coefficients are nondecreasing along prefixes. -/

@[expose] public section


namespace Vatter

open PowerSeries

theorem filteredCoeff_none_succ (b l γ : ℝ) (n : ℕ) :
    filteredCoeff b l γ none (n + 1) = (b - l) * b ^ n * γ := by
  simp [filteredCoeff, filteredSeries]

theorem filteredCoeff_empty_succ (b l γ : ℝ) (n : ℕ) :
    filteredCoeff b l γ (some []) (n + 1) = (b - l) * b ^ n * (1 + γ) := by
  unfold filteredCoeff filteredSeries
  rw [optionSeries_some, hostSeries_empty, ← (C (R := ℝ)).map_one, ← map_add,
    coeff_mul_C, coeff_smooth_succ]

/-- Once a test at rank two or later is nonpositive it stays nonpositive under (G). -/
theorem filteredCoeff_nonpos_after {b l γ : ℝ} {W : Option Word}
    (hG : SmoothedOrder b l γ W) {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j)
    (h : filteredCoeff b l γ W i ≤ 0) : filteredCoeff b l γ W j ≤ 0 := by
  induction hij with
  | refl => exact h
  | @step n hin hprev => exact hG n (hi.trans hin) hprev

/-- A positive test forces positivity backwards to rank two under (G). -/
theorem filteredCoeff_pos_before {b l γ : ℝ} {W : Option Word}
    (hG : SmoothedOrder b l γ W) {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j)
    (h : 0 < filteredCoeff b l γ W j) : 0 < filteredCoeff b l γ W i :=
  lt_of_not_ge fun hn => h.not_ge (filteredCoeff_nonpos_after hG hi hij hn)

private theorem prefix_of_lastPrefix {d : ℕ} {S T : Word} (h : lastPrefix d T = some S) :
    S <+: T := by
  obtain ⟨a, Y, rfl, _, _⟩ := (lastPrefix_eq_some_iff d T S).mp h
  exact List.prefix_append _ _

private theorem filteredCoeff_one_lastPrefix {b l γ : ℝ} (hδ : l - b ≤ 1) {T : Word}
    (hT : ∀ a ∈ T, 0 < a) (hn : T ≠ []) (d : ℕ) :
    filteredCoeff b l γ (lastPrefix d T) 1 ≤ filteredCoeff b l γ (some T) 1 := by
  have hsum := T.sum_pos hT hn
  rw [filteredCoeff_one, filteredCoeff_one, profile_one hsum, profile_zero]
  cases hlast : lastPrefix d T with
  | none => simp only [profile_none]; linarith
  | some S =>
      rw [profile_zero]
      by_cases hS : S = []
      · subst S
        simp only [profile_empty, Nat.one_ne_zero, ite_false]
        linarith
      · rw [profile_one (S.sum_pos
          (fun a ha => hT a ((prefix_of_lastPrefix hlast).mem ha)) hS)]

/-- Positive parts are nondecreasing if every proper prefix obeys (G). -/
theorem filtered_positive_prefix {b l γ : ℝ} (hb : 0 ≤ b) (hbl : b ≤ l) (hδ : l - b ≤ 1)
    (hγ : 0 ≤ γ) {X : Word} (hX : ∀ a ∈ X, 0 < a)
    (hG : ∀ T : Word, T <+: X → T ≠ X → SmoothedOrder b l γ (some T))
    (i : ℕ) {U V : Word} (hUV : U <+: V) (hVX : V <+: X) :
    max 0 (filteredCoeff b l γ (some U) i) ≤ max 0 (filteredCoeff b l γ (some V) i) := by
  have hnonpos (n : ℕ) {c : ℝ} (hc : 0 ≤ c) : (b - l) * b ^ n * c ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbl) (pow_nonneg hb n)) hc
  induction i using Nat.strong_induction_on generalizing U V with
  | ind i ih =>
      obtain ⟨Y, rfl⟩ := hUV
      induction Y using List.reverseRecOn with
      | nil => simp
      | append_singleton Y a hY =>
          rw [← List.append_assoc] at hVX ⊢
          let T := U ++ Y
          have hTX : T <+: X := (List.prefix_append T [a]).trans hVX
          refine (hY hTX).trans ?_
          by_cases hpos : 0 < filteredCoeff b l γ (some T) i
          · rw [max_eq_right hpos.le]
            apply le_trans _ (le_max_right _ _)
            apply sub_nonneg.mp
            rw [filteredCoeff_append_diff]
            apply Finset.sum_nonneg
            intro d hd
            let j := i - (d + 1)
            have hdi := (Finset.mem_range.mp hd).trans_le (min_le_right a i)
            have hj : j < i := Nat.sub_lt ((Nat.zero_le d).trans_lt hdi) (Nat.succ_pos d)
            have hproper : T ≠ X := by
              have hlen : T.length + 1 ≤ X.length := by
                simpa [T, Nat.add_assoc] using hVX.length_le
              exact fun h => (Nat.succ_le_iff.mp hlen).ne (congrArg List.length h)
            have hT : ∀ c ∈ T, 0 < c := fun c hc => hX c (hTX.mem hc)
            change 0 ≤ filteredCoeff b l γ (some T) j - filteredCoeff b l γ (lastPrefix d T) j
            apply sub_nonneg.mpr
            by_cases hj0 : j = 0
            · rw [hj0, filteredCoeff_zero, filteredCoeff_zero, profile_zero]
              cases lastPrefix d T <;> simp
            · have hn : T ≠ [] := by
                intro he
                rw [he, show i = i - 1 + 1 by omega, filteredCoeff_empty_succ] at hpos
                exact hpos.not_ge (hnonpos _ (add_nonneg zero_le_one hγ))
              by_cases hj1 : j = 1
              · rw [hj1]
                exact filteredCoeff_one_lastPrefix hδ hT hn d
              · have hj2 : 2 ≤ j := by omega
                have hp := filteredCoeff_pos_before (hG T hTX hproper) hj2 hj.le hpos
                cases hlast : lastPrefix d T with
                | none =>
                    apply le_trans _ hp.le
                    rw [show j = (j - 1) + 1 by omega, filteredCoeff_none_succ]
                    exact hnonpos _ hγ
                | some S =>
                    have hm := ih j hj (prefix_of_lastPrefix hlast) hTX
                    rw [max_eq_right hp.le] at hm
                    exact (le_max_right _ _).trans hm
          · exact (max_eq_left (le_of_not_gt hpos)).le.trans (le_max_left _ _)

end Vatter
