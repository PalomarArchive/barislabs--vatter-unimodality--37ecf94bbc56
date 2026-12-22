module

public import AuxiliaryPoleOne

/-! The gain reserve obtained from a witness at or above the auxiliary cutoff. -/

@[expose] public section


namespace Vatter

open PowerSeries

noncomputable section

theorem appliedGainCoeff_eq_aux_diff {M : ℕ} (l : ℝ) {Y : Word} (hY : Bounded M Y) (i : ℕ) :
    appliedGainCoeff M 1 l Y i =
      auxiliaryCoeff M l (some (Y ++ [M])) i - auxiliaryCoeff M l (some Y) i := by
  unfold appliedGainCoeff auxiliaryCoeff filteredCoeff filteredSeries
  rw [gain_eq_append M Y hY, mul_sub, map_sub, optionSeries_some, optionSeries_some]
  simp [mul_add]

private theorem aux_prev_pos_of_raw {M i : ℕ} (hM : 3 ≤ M) {l : ℝ} (hl : 1 < l)
    (hlc : l ≤ auxiliaryCutoff M) {T : Word} (hTp : PositiveHost T) (hT : Bounded M T)
    (hi : 2 ≤ i) (hraw : l * profile (some T) i < profile (some T) (i + 1)) :
    0 < auxiliaryCoeff M l (some T) i := by
  by_contra! hh
  have h := auxiliaryPoleOne_decay hM hl hlc hTp hT i hi hh
  have hs := auxiliaryCoeff_step M l (some T) (by omega : 0 < i)
  linarith only [h, hs, hraw]

private theorem auxiliary_window_diff (M : ℕ) (l : ℝ) (Y : Word) {j d : ℕ} (hd : d < j) :
    auxiliaryCoeff M l (some Y) j - auxiliaryCoeff M l (some Y) (j - d) =
      witnessWindowSum Y j d - l * witnessWindowSum Y (j - 1) d := by
  rw [← witnessWindowSum_tilt]
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hs := auxiliaryCoeff_step M l (some Y) (by omega : 0 < j - (d + 1))
      rw [show j - (d + 1) + 1 = j - d by omega, show j - (d + 1) = j - d - 1 by omega] at hs
      rw [show j - d.succ = j - d - 1 by omega]
      linarith only [hs]

private theorem ordinary_end_diff_at_window {M j : ℕ} (hM : 0 < M) (hj : M < j) {Y : Word}
    (hY : Bounded M Y) (l : ℝ) :
    profile (some (Y ++ [M])) (j + 1) - l * profile (some (Y ++ [M])) j =
      witnessWindowSum Y j M - l * witnessWindowSum Y (j - 1) M := by
  rw [← witnessWindowSum_tilt]
  simpa [backwardWindow] using ordinary_end_diff_window hM hY (by omega : M < j + 1) l

private theorem window_den_front_pos {j d : ℕ} (hdj : d ≤ j) {Y : Word}
    (hden : 0 < witnessWindowSum Y (j - 1) d) : 0 < profile (some Y) (j - d) := by
  by_contra! hh
  have hzero := le_antisymm hh (profile_nonneg Y _)
  have hw := (profile_eq_zero_iff Y _).mp hzero
  have hsum : witnessWindowSum Y (j - 1) d = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hs' := Finset.mem_range.mp hs
    exact (profile_eq_zero_iff Y _).mpr (by omega)
  exact hden.not_ge hsum.le

private theorem short_window_front_nonneg {M j d : ℕ} (hj : M < j) (hd₁ : 0 < d) (hdM : d ≤ M)
    {Y : Word} (h : witnessWindowRatio Y j d = witnessRate M Y j)
    (hden : 0 < witnessWindowSum Y (j - 1) d) :
    witnessRate M Y j * profile (some Y) (j - d) ≤ profile (some Y) (j - d + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd₁.ne'
  have h₀ := witnessWindow_tilt_eq_zero h hden
  have h₁ := witnessWindow_tilt_nonpos (Y := Y) hj (show k ≤ M by omega)
  rw [Finset.sum_range_succ] at h₀
  rw [show j - k.succ + 1 = j - k by omega, show j - k.succ = j - k - 1 by omega]
  linarith only [h₀, h₁]

theorem auxiliary_positive_at_witness {M j : ℕ} (hM : 3 ≤ M) (hj : M < j) {l : ℝ}
    (hl : 1 < l) (hlc : l < auxiliaryCutoff M) {Y : Word}
    (hYp : PositiveHost Y) (hY : Bounded M Y) (hWitness : auxiliaryCutoff M ≤ witnessRate M Y j) :
    0 < auxiliaryCoeff M l (some Y) j ∨ 0 < auxiliaryCoeff M l (some (Y ++ [M])) j := by
  let rate := witnessRate M Y j
  have hlRate : l < rate := hlc.trans_le hWitness
  have hRate : 0 < rate := (zero_lt_one.trans hl).trans hlRate
  obtain ⟨i, hi, _, hden, hratio⟩ | ⟨d, hd₁, hdM, hden, hratio⟩ := witnessRate_attains hRate
  · left
    have hraw : l * profile (some Y) (i - 1) < profile (some Y) i :=
      (lt_div_iff₀ hden).mp (hlRate.trans_eq hratio.symm)
    have hx := aux_prev_pos_of_raw hM hl hlc.le hYp hY (i := i - 1) (by omega)
      (by simpa only [show i - 1 + 1 = i by omega] using hraw)
    exact filteredCoeff_pos_before (auxiliaryPoleOne_order hM hl hlc.le hYp hY)
      (by omega) (by omega) hx
  · have hwin : l * witnessWindowSum Y (j - 1) d < witnessWindowSum Y j d :=
      (lt_div_iff₀ hden).mp (hlRate.trans_eq hratio.symm)
    by_cases hd : d = M
    · right
      subst d
      have hPos : PositiveHost (Y ++ [M]) :=
        positive_max_split (by omega) hYp (by simp [PositiveHost])
      apply aux_prev_pos_of_raw hM hl hlc.le hPos (bounded_snoc_max hY) (by omega)
      have hh := ordinary_end_diff_at_window (by omega) hj hY l
      linarith only [hh, hwin]
    · left
      have hfront := short_window_front_nonneg hj (by omega) hdM hratio hden
      have hfrontpos := window_den_front_pos (hdM.trans hj.le) hden
      have hraw := (mul_lt_mul_of_pos_right hlRate hfrontpos).trans_le hfront
      have hp := aux_prev_pos_of_raw hM hl hlc.le hYp hY (i := j-d) (by omega) hraw
      have hs := auxiliary_window_diff M l Y (show d < j by omega)
      linarith only [hs, hp, hwin]

theorem auxiliary_appliedGain_nonneg {M j i : ℕ} (hM : 3 ≤ M) (hj : M < j) (hi : i ≤ j)
    {l : ℝ} (hl : 1 < l) (hlc : l < auxiliaryCutoff M) {Y : Word}
    (hYp : PositiveHost Y) (hY : Bounded M Y) (hWitness : auxiliaryCutoff M ≤ witnessRate M Y j) :
    0 ≤ appliedGainCoeff M 1 l Y i := by
  obtain rfl | rfl | h₂ : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
  · simp
  · rw [appliedGainCoeff_succ]
    simp [coeff_mul_range, Finset.sum_range_succ, gain_coeff_nonneg hY 1]
  · have hYP : PositiveHost (Y ++ [M]) := positive_max_split (by omega) hYp (by simp [PositiveHost])
    have hYPB := bounded_snoc_max hY
    have hGY := auxiliaryPoleOne_order hM hl hlc.le hYp hY
    have hGYP := auxiliaryPoleOne_order hM hl hlc.le hYP hYPB
    have hG (P : Word) (hp : P <+: Y ++ [M]) (_ : P ≠ Y ++ [M]) :=
      auxiliaryPoleOne_order hM hl hlc.le (hYP.prefix hp) (hYPB.of_prefix hp)
    have hδ : l - 1 ≤ 1 := by linarith only [hlc, (auxiliaryCutoff_bounds M).2]
    have hs := filtered_positive_prefix zero_le_one hl.le hδ (auxiliaryCorrection_nonneg hM)
      hYP hG i (List.prefix_append Y [M]) (List.prefix_refl _)
    change max 0 (auxiliaryCoeff M l (some Y) i) ≤
      max 0 (auxiliaryCoeff M l (some (Y ++ [M])) i) at hs
    have hp : 0 < auxiliaryCoeff M l (some (Y ++ [M])) i := by
      obtain h | h := auxiliary_positive_at_witness hM hj hl hlc hYp hY hWitness
      · have hp := filteredCoeff_pos_before hGY h₂ hi h
        exact (lt_max_iff.mp (hp.trans_le ((le_max_right _ _).trans hs))).resolve_left (lt_irrefl _)
      · exact filteredCoeff_pos_before hGYP h₂ hi h
    rw [appliedGainCoeff_eq_aux_diff l hY, sub_nonneg]
    exact (le_max_right _ _).trans (hs.trans_eq (max_eq_right hp.le))

theorem appliedGainCoeff_pole_one (M : ℕ) (l : ℝ) (Y : Word) (i : ℕ) :
    appliedGainCoeff M 1 l Y i = coeff i (gain M Y) -
      (l - 1) * ∑ r ∈ Finset.range i, coeff r (gain M Y) := by
  cases i with
  | zero => simp
  | succ i =>
      have hsum (n : ℕ) : coeff n (geomSeries 1 * gain M Y) =
          ∑ r ∈ Finset.range (n + 1), coeff r (gain M Y) := by
        rw [mul_comm, coeff_mul_range]
        simp
      rw [appliedGainCoeff_succ, hsum, hsum, Finset.sum_range_succ]
      ring

/-- A witness at the cutoff forces the gain reserve through its entire initial segment. -/
theorem auxiliary_gain_lower {M j i : ℕ} (hM : 3 ≤ M) (hj : M < j) (hi : i ≤ j)
    {Y : Word} (hYp : PositiveHost Y) (hY : Bounded M Y)
    (hWitness : auxiliaryCutoff M ≤ witnessRate M Y j) :
    (auxiliaryCutoff M - 1) * (∑ r ∈ Finset.range i, coeff r (gain M Y)) ≤ coeff i (gain M Y) := by
  let S := ∑ r ∈ Finset.range i, coeff r (gain M Y)
  let P := coeff i (gain M Y)
  have hclosed : IsClosed {l : ℝ | (l - 1) * S ≤ P} :=
    isClosed_le ((continuous_id.sub continuous_const).mul continuous_const) continuous_const
  have hs : Set.Ioo 1 (auxiliaryCutoff M) ⊆ {l : ℝ | (l - 1) * S ≤ P} := by
    intro l hl
    have hh := auxiliary_appliedGain_nonneg hM hj hi hl.1 hl.2 hYp hY hWitness
    rw [appliedGainCoeff_pole_one, sub_nonneg] at hh
    exact hh
  have hcut := (auxiliaryCutoff_bounds M).1
  exact closure_minimal hs hclosed (by rw [closure_Ioo hcut.ne]; exact ⟨hcut.le, le_rfl⟩)

end

end Vatter
