module

public import EarlyCuts

/-! The finite maximum of the ordinary ratios and the windows in Sections 4 and 6.1. -/

@[expose] public section


namespace Vatter

noncomputable section

/-- Sum of the `d` ranks ending at rank `j`. The witness uses widths at most `j`. -/
def witnessWindowSum (Y : Word) (j d : ℕ) : ℝ :=
  ∑ s ∈ Finset.range d, profile (some Y) (j - s)

def witnessWindowRatio (Y : Word) (j d : ℕ) : ℝ :=
  witnessWindowSum Y j d / witnessWindowSum Y (j - 1) d

private def ordinaryWitnessSet (M : ℕ) (Y : Word) (j : ℕ) : Finset ℝ := by
  classical
  exact insert 0 ((Finset.Ioc j Y.sum).image (ordinaryRatio Y) ∪
    (Finset.Icc 1 M).image (witnessWindowRatio Y j))

private theorem zero_mem_ordinaryWitnessSet (M : ℕ) (Y : Word) (j : ℕ) :
    0 ∈ ordinaryWitnessSet M Y j := by simp [ordinaryWitnessSet]

/-- The unweighted witness rate `λ_j`, with zero as a floor and ratios beyond support omitted. -/
@[no_expose] def witnessRate (M : ℕ) (Y : Word) (j : ℕ) : ℝ :=
  (ordinaryWitnessSet M Y j).max' ⟨0, zero_mem_ordinaryWitnessSet M Y j⟩

theorem witnessRate_nonneg (M : ℕ) (Y : Word) (j : ℕ) : 0 ≤ witnessRate M Y j :=
  Finset.le_max' _ _ (zero_mem_ordinaryWitnessSet M Y j)

theorem ordinaryRatio_le_witnessRate {M i j : ℕ} (Y : Word) (hi : j < i) :
    ordinaryRatio Y i ≤ witnessRate M Y j := by
  by_cases h : i ≤ Y.sum
  · classical
    apply Finset.le_max' (ordinaryWitnessSet M Y j)
    simp only [ordinaryWitnessSet, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_Ioc.mpr ⟨hi, h⟩)))
  · rw [ordinaryRatio, (profile_eq_zero_iff Y i).mpr (lt_of_not_ge h), zero_div]
    exact witnessRate_nonneg M Y j

theorem witnessWindowRatio_le_witnessRate {M j d : ℕ} (Y : Word) (hd₁ : 1 ≤ d) (hdM : d ≤ M) :
    witnessWindowRatio Y j d ≤ witnessRate M Y j := by
  classical
  apply Finset.le_max' (ordinaryWitnessSet M Y j)
  simp only [ordinaryWitnessSet, Finset.mem_insert, Finset.mem_union]
  exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hd₁, hdM⟩)))

/-- Testing the individual candidate ratios is sufficient for an upper bound. -/
theorem witnessRate_le_of_ratios {M j : ℕ} {Y : Word} {l : ℝ} (hl : 0 ≤ l)
    (hafter : ∀ i > j, ordinaryRatio Y i ≤ l)
    (hwin : ∀ d ≥ 1, d ≤ M → witnessWindowRatio Y j d ≤ l) : witnessRate M Y j ≤ l := by
  classical
  apply Finset.max'_le
  intro r hr
  simp only [ordinaryWitnessSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_Ioc, Finset.mem_Icc] at hr
  rcases hr with rfl | ⟨i, hi, rfl⟩ | ⟨d, hd, rfl⟩
  · exact hl
  · exact hafter i hi.1
  · exact hwin d hd.1 hd.2

theorem witnessWindowSum_nonneg (Y : Word) (j d : ℕ) : 0 ≤ witnessWindowSum Y j d :=
  Finset.sum_nonneg fun s _ => profile_nonneg Y (j - s)

private theorem ratio_le_iff_mul {a c l : ℝ} (hc : 0 ≤ c) (hzero : c = 0 → a = 0) (hl : 0 ≤ l) :
    a / c ≤ l ↔ a ≤ l * c := by
  obtain hc | hc := hc.lt_or_eq
  · exact div_le_iff₀ hc
  · simp [← hc, hzero hc.symm, hl]

theorem ordinaryRatio_le_iff_mul {Y : Word} {i : ℕ} (hi : 0 < i) {l : ℝ} (hl : 0 ≤ l) :
    ordinaryRatio Y i ≤ l ↔ profile (some Y) i ≤ l * profile (some Y) (i - 1) := by
  apply ratio_le_iff_mul (profile_nonneg Y _ ) _ hl
  intro hz
  have hw := (profile_eq_zero_iff Y (i - 1)).mp hz
  exact (profile_eq_zero_iff Y i).mpr (by omega)

theorem witnessWindowSum_zero_of_prev_zero {Y : Word} {j d : ℕ} (hdj : d ≤ j)
    (h : witnessWindowSum Y (j - 1) d = 0) : witnessWindowSum Y j d = 0 := by
  unfold witnessWindowSum
  apply Finset.sum_eq_zero
  intro s hs
  have hsd := Finset.mem_range.mp hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun r => profile (some Y) (j - 1 - r)) (fun r _ => profile_nonneg Y _)).mp h
  have hprev := (profile_eq_zero_iff Y (j - 1 - s)).mp (hz s hs)
  exact (profile_eq_zero_iff Y (j - s)).mpr (by omega)

theorem witnessWindowRatio_le_iff_mul {Y : Word} {j d : ℕ} (hdj : d ≤ j) {l : ℝ} (hl : 0 ≤ l) :
    witnessWindowRatio Y j d ≤ l ↔ witnessWindowSum Y j d ≤ l * witnessWindowSum Y (j - 1) d :=
  ratio_le_iff_mul (witnessWindowSum_nonneg Y _ _ ) (witnessWindowSum_zero_of_prev_zero hdj) hl

theorem witnessRate_le_iff_mul {M j : ℕ} (hj : M < j) {Y : Word} {l : ℝ} (hl : 0 ≤ l) :
    witnessRate M Y j ≤ l ↔
      (∀ i > j, profile (some Y) i ≤ l * profile (some Y) (i - 1)) ∧
      (∀ d ≥ 1, d ≤ M → witnessWindowSum Y j d ≤ l * witnessWindowSum Y (j - 1) d) := by
  constructor
  · intro h
    exact ⟨fun i hi => (ordinaryRatio_le_iff_mul (by omega) hl).mp
      ((ordinaryRatio_le_witnessRate Y hi).trans h),
      fun d hd₁ hdM => (witnessWindowRatio_le_iff_mul (by omega) hl).mp
        ((witnessWindowRatio_le_witnessRate Y hd₁ hdM).trans h)⟩
  · rintro ⟨hafter, hwin⟩
    exact witnessRate_le_of_ratios hl
      (fun i hi => (ordinaryRatio_le_iff_mul (by omega) hl).mpr (hafter i hi))
      (fun d hd₁ hdM => (witnessWindowRatio_le_iff_mul (by omega) hl).mpr (hwin d hd₁ hdM))

theorem witnessRate_attains {M j : ℕ} {Y : Word} (h : 0 < witnessRate M Y j) :
    (∃ i, j < i ∧ i ≤ Y.sum ∧ 0 < profile (some Y) (i - 1) ∧
      ordinaryRatio Y i = witnessRate M Y j) ∨
    (∃ d, 1 ≤ d ∧ d ≤ M ∧ 0 < witnessWindowSum Y (j - 1) d ∧
      witnessWindowRatio Y j d = witnessRate M Y j) := by
  classical
  have hw : witnessRate M Y j ∈ ordinaryWitnessSet M Y j := Finset.max'_mem _ _
  simp only [ordinaryWitnessSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_Ioc, Finset.mem_Icc] at hw
  rcases hw with he | ⟨i, hi, he⟩ | ⟨d, hd, he⟩
  · simp [he] at h
  · refine Or.inl ⟨i, hi.1, hi.2, ?_, he⟩
    exact (profile_pos_iff Y _).mpr (by omega)
  · refine Or.inr ⟨d, hd.1, hd.2, ?_, he⟩
    by_contra! hzero
    have hden := le_antisymm hzero (witnessWindowSum_nonneg Y _ _)
    rw [← he, witnessWindowRatio, hden, div_zero] at h
    exact h.false

theorem witnessWindowSum_next (Y : Word) (j d : ℕ) :
    witnessWindowSum Y (j + 1) (d + 1) =
      profile (some Y) (j + 1) + witnessWindowSum Y j d := by
  simp [witnessWindowSum, Finset.sum_range_succ', add_comm]

theorem witnessRate_next_le {M j : ℕ} (hj : M < j) (Y : Word) :
    witnessRate M Y (j + 1) ≤ witnessRate M Y j := by
  have hl := witnessRate_nonneg M Y j
  obtain ⟨hafter, hwin⟩ := (witnessRate_le_iff_mul hj hl).mp le_rfl
  apply (witnessRate_le_iff_mul (by omega : M < j + 1) hl).mpr
  refine ⟨fun i hi => hafter i (by omega), ?_⟩
  intro d hd₁ hdM
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hprev := witnessWindowSum_next Y (j - 1) d
  rw [show j - 1 + 1 = j by omega] at hprev
  rw [witnessWindowSum_next, Nat.add_sub_cancel, hprev, mul_add]
  have hnow := hafter (j + 1) (Nat.lt_succ_self j)
  rw [Nat.add_sub_cancel] at hnow
  apply add_le_add hnow
  by_cases hd : d = 0
  · subst d; simp [witnessWindowSum]
  · exact hwin d (by omega) (by omega)

theorem witnessRate_antitone {M j v : ℕ} (hj : M < j) (hjv : j ≤ v) (Y : Word) :
    witnessRate M Y v ≤ witnessRate M Y j := by
  induction hjv with
  | refl => exact le_rfl
  | @step n hn ih => exact (witnessRate_next_le (hj.trans_le hn) Y).trans ih

end

end Vatter
