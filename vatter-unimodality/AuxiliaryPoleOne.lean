module

public import AuxiliaryLocal
public import ConstantProfiles

/-! The global pole-one comparison, proved by the last-position columns. -/

@[expose] public section


namespace Vatter

open PowerSeries

noncomputable section

private theorem filtered_columns_at_correction {m : ℕ} (b l γ : ℝ) {T : Word}
    (hT : Bounded m T) : filteredSeries b l γ (some T) =
      smoothFactor b l * (1 - C γ * kernel m) +
        ∑ d ∈ Finset.range m, X ^ (d + 1) * filteredSeries b l γ (lastPrefix d T) := by
  simp only [filteredSeries, optionSeries_some]
  rw [hostSeries_recurrence T hT]
  have hs : (∑ d ∈ Finset.range m, X ^ (d + 1) *
      (smoothFactor b l * (optionSeries (lastPrefix d T) + C γ))) =
      smoothFactor b l * (∑ d ∈ Finset.range m, X ^ (d + 1) * optionSeries (lastPrefix d T)) +
        smoothFactor b l * (C γ * ∑ d ∈ Finset.range m, X ^ (d + 1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hs, kernel]
  ring

private theorem coeff_poleOne {j : ℕ} (hj : 0 < j) (l : ℝ) :
    coeff j (smoothFactor 1 l) = 1 - l := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp

private theorem auxiliary_residual_coeff {m i : ℕ} (hi : m < i) (l γ : ℝ) :
    coeff i (smoothFactor 1 l * (1 - C γ * kernel m)) =
      (1 - l) * (1 - ((m : ℝ) - 1) * γ) := by
  have he : smoothFactor 1 l * (1 - C γ * kernel m) =
      smoothFactor 1 l * C (1 + γ) -
        ∑ d ∈ Finset.range m, X ^ (d + 1) * (smoothFactor 1 l * C γ) := by
    rw [← Finset.sum_mul, kernel, map_add, map_one]
    ring
  rw [he, map_sub, map_sum, coeff_mul_C, coeff_poleOne (by omega)]
  have hs : (∑ d ∈ Finset.range m, coeff i (X ^ (d + 1) * (smoothFactor 1 l * C γ))) =
      ∑ _d ∈ Finset.range m, (1 - l) * γ := by
    apply Finset.sum_congr rfl
    intro d hd
    have hh := Finset.mem_range.mp hd
    rw [coeff_X_pow_mul', ite_eq_left (by omega), coeff_mul_C, coeff_poleOne (by omega)]
  rw [hs]
  simp
  ring

theorem auxiliary_columns {M m i : ℕ} (hi : m < i) (l : ℝ) {T : Word} (hT : Bounded m T) :
    auxiliaryCoeff M l (some T) i = (1 - l) * (1 - ((m : ℝ) - 1) * auxiliaryCorrection M) +
      ∑ d ∈ Finset.range m, auxiliaryCoeff M l (lastPrefix d T) (i - (d + 1)) := by
  unfold auxiliaryCoeff filteredCoeff
  rw [filtered_columns_at_correction 1 l (auxiliaryCorrection M) hT, map_add,
    auxiliary_residual_coeff hi, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [coeff_X_pow_mul', ite_eq_left (by have := Finset.mem_range.mp hd; omega)]

private theorem aux_column_proper {T P : Word} {d : ℕ} (hP : lastPrefix d T = some P) :
    P <+: T ∧ P.length < T.length := by
  obtain ⟨a, S, rfl, _, _⟩ := (lastPrefix_eq_some_iff d T P).mp hP
  exact ⟨List.prefix_append _ _, by simp⟩

private theorem empty_auxiliaryCoeff_eq {M : ℕ} {l : ℝ} {j : ℕ} (hj : 0 < j) :
    auxiliaryCoeff M l (some []) j = (1 - l) * (1 + auxiliaryCorrection M) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold auxiliaryCoeff
  rw [filteredCoeff_empty_succ]
  simp

/-- At pole one a nonpositive auxiliary coefficient cannot increase at the next rank. -/
theorem auxiliaryPoleOne_decay {M : ℕ} (hM : 3 ≤ M) {l : ℝ} (hl : 1 < l)
    (hlc : l ≤ auxiliaryCutoff M) {T : Word} (hTp : PositiveHost T) (hTB : Bounded M T)
    (i : ℕ) (hi : 2 ≤ i) (hn : auxiliaryCoeff M l (some T) i ≤ 0) :
    auxiliaryCoeff M l (some T) (i + 1) ≤ auxiliaryCoeff M l (some T) i := by
  have hδ : l - 1 ≤ 1 := by linarith only [hlc, (auxiliaryCutoff_bounds M).2]
  have hγ := auxiliaryCorrection_nonneg hM
  induction hlen : T.length using Nat.strong_induction_on generalizing T i with
  | ind n ih =>
      by_cases hconst : ConstantProfile T
      · have hs := auxiliaryCoeff_step M l (some T) (by omega : 0 < i)
        have hraw : profile (some T) (i + 1) ≤ l * profile (some T) i := by
          by_cases hw : i + 1 ≤ T.sum
          · rw [hconst (i + 1), ite_eq_left hw, hconst i, ite_eq_left (by omega), mul_one]
            exact hl.le
          · rw [hconst (i + 1), ite_eq_right hw]
            exact mul_nonneg (by linarith only [hl]) (profile_nonneg T i)
        linarith only [hs, hraw]
      have hnempty : T ≠ [] := fun h => hconst (h ▸ constantProfile_empty)
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp
        (mt List.max?_eq_none_iff.mp hnempty)
      have hm' := List.max?_eq_some_iff.mp hm
      have hmM := hTB m hm'.1
      have hm₂ : 2 ≤ m := by
        by_contra! hh
        exact hconst (constantProfile_of_units (fun a ha => (hm'.2 a ha).trans (by omega)))
      obtain ⟨H, Y, hsplit⟩ := List.append_of_mem hm'.1
      have hpreH : H <+: T := by rw [hsplit]; exact List.prefix_append _ _
      have hYmem : ∀ a ∈ Y, a ∈ T := fun a ha => by simp [hsplit, ha]
      have hH := Bounded.of_prefix hm'.2 hpreH
      have hY : Bounded m Y := fun a ha => hm'.2 _ (hYmem a ha)
      have hpH := hTp.prefix hpreH
      have hpY : PositiveHost Y := fun a ha => hTp _ (hYmem a ha)
      have hne : H ≠ [] ∨ Y ≠ [] := by
        by_contra! hh
        apply hconst
        rw [hsplit, hh.1, hh.2]
        exact constantProfile_singleton m
      have h₂ := profile_two_of_max_split hm₂ hH hY hpH hpY hne
      by_cases hiM : i ≤ m
      · rw [hsplit] at hn ⊢
        exact auxiliary_decay_through_max hM hl hlc hH hY hi hiM h₂ hn
      by_cases hshort : i = m + 1 ∧ 2 - 1 / (M : ℝ) < l
      · rw [hshort.1, hsplit] at hn ⊢
        exact auxiliary_decay_after_max hM hm₂ hmM hlc hshort.2 hH hY h₂ hn
      have hiM' : m < i := lt_of_not_ge hiM
      have hG (P : Word) (hP : P <+: T) (hne : P ≠ T) :
          SmoothedOrder 1 l (auxiliaryCorrection M) (some P) := by
        have hlen' : P.length < n := by
          rw [← hlen]
          exact lt_of_le_of_ne hP.length_le (fun hh => hne (hP.eq_of_length hh))
        intro j hj hjn
        exact (ih P.length hlen' (hTp.prefix hP) (hTB.of_prefix hP) j hj hjn rfl).trans hjn
      have hcol (d : ℕ) (hd : d < m) : ∃ P, lastPrefix d T = some P := by
        rw [hsplit, lastPrefix_split hd]
        cases lastPrefix d Y <;> simp
      let old (d : ℕ) := auxiliaryCoeff M l (lastPrefix d T) (i - (d + 1))
      let new (d : ℕ) := auxiliaryCoeff M l (lastPrefix d T) (i + 1 - (d + 1))
      have hfirst : new 0 ≤ 0 := by
        obtain ⟨P, hP⟩ := hcol 0 (by omega)
        have hp := (aux_column_proper hP).1
        have hs := filtered_positive_prefix zero_le_one hl.le hδ hγ hTp hG i hp (List.prefix_refl T)
        change max 0 (auxiliaryCoeff M l (some P) i) ≤ max 0 (auxiliaryCoeff M l (some T) i) at hs
        unfold new
        rw [hP, Nat.add_sub_cancel]
        exact (le_max_right _ _).trans (hs.trans_eq (max_eq_left hn))
      have hpos (d : ℕ) (hd : d + 1 < m) : max 0 (new (d + 1)) ≤ max 0 (old d) := by
        obtain ⟨P, hP⟩ := hcol d (by omega)
        obtain ⟨Q, hQ⟩ := hcol (d + 1) hd
        have hnest := lastPrefix_nested (Nat.le_succ d) hP hQ
        have hs := filtered_positive_prefix zero_le_one hl.le hδ hγ hTp hG (i - (d + 1)) hnest
          (aux_column_proper hP).1
        unfold old new
        rw [hP, hQ, show i + 1 - (d + 1 + 1) = i - (d + 1) by omega]
        exact hs
      have hneg : (∑ d ∈ Finset.range m, max 0 (-old d)) ≤
          ∑ d ∈ Finset.range m, max 0 (-new d) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdm := Finset.mem_range.mp hd
        by_cases ho : old d < 0
        · apply max_le_max_left
          apply neg_le_neg
          obtain ⟨P, hP⟩ := hcol d hdm
          let j := i - (d + 1)
          have hj : 0 < j := by dsimp [j]; omega
          have hnew : i + 1 - (d + 1) = j + 1 := by dsimp [j]; omega
          simp only [old, hP] at ho
          change auxiliaryCoeff M l (some P) j < 0 at ho
          simp only [old, new, hP, hnew]
          by_cases hj₂ : 2 ≤ j
          · obtain ⟨hp, hpl⟩ := aux_column_proper hP
            have hPl : P.length < n := by omega
            exact ih P.length hPl (hTp.prefix hp) (hTB.of_prefix hp) j hj₂ ho.le rfl
          · have hj₁ : j = 1 := by omega
            have hij : i = m + 1 := by dsimp [j] at hj₁; omega
            have hlow : l ≤ 2 - 1 / (M : ℝ) :=
              le_of_not_gt (fun hh => hshort ⟨hij, hh⟩)
            by_cases he : P = []
            · subst P
              rw [empty_auxiliaryCoeff_eq (by omega : 0 < j + 1), empty_auxiliaryCoeff_eq hj]
            · have hp := hTp.prefix (aux_column_proper hP).1
              rw [hj₁] at ho
              exact False.elim (ho.not_ge (auxiliaryCoeff_one_nonneg hM hlow (hp.sum_pos he)))
        · rw [max_eq_left (neg_nonpos.mpr (le_of_not_gt ho))]
          exact le_max_left _ _
      rw [auxiliary_columns (by omega : m < i + 1) l hm'.2,
        auxiliary_columns hiM' l hm'.2]
      exact add_le_add le_rfl (column_sum_le_of_parts (by omega) hfirst hpos hneg)

theorem auxiliaryPoleOne_order {M : ℕ} (hM : 3 ≤ M) {l : ℝ} (hl : 1 < l)
    (hlc : l ≤ auxiliaryCutoff M) {T : Word} (hTp : PositiveHost T) (hT : Bounded M T) :
    SmoothedOrder 1 l (auxiliaryCorrection M) (some T) := by
  intro i hi hn
  exact (auxiliaryPoleOne_decay hM hl hlc hTp hT i hi hn).trans hn

end

end Vatter
