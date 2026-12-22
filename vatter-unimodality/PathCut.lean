module

public import FailureSetup

/-! The last positive cut and the nonnegative tail and gain used by the rectangle. -/

@[expose] public section


namespace Vatter

open Set PowerSeries

noncomputable section

private def cutCandidates (M : ℕ) (b : ℝ) (H : Word) : Finset ℕ := by
  classical
  exact insert 1 ((Finset.range (H.sum + 1)).filter fun i => 2 ≤ i ∧ 0 < pathCoeff M b (some H) i)

private theorem one_mem_cut (M : ℕ) (b : ℝ) (H : Word) : 1 ∈ cutCandidates M b H := by
  simp [cutCandidates]

/-- Last strictly positive smoothed rank from degree two, with default one. -/
@[no_expose] def pathCut (M : ℕ) (b : ℝ) (H : Word) : ℕ :=
  (cutCandidates M b H).max' ⟨1, one_mem_cut M b H⟩

theorem one_le_pathCut (M : ℕ) (b : ℝ) (H : Word) : 1 ≤ pathCut M b H :=
  Finset.le_max' _ _ (one_mem_cut M b H)

theorem pathCoeff_nonpos_above_weight {M : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {H : Word} {i : ℕ} (hi : H.sum < i) : pathCoeff M b (some H) i ≤ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  unfold pathCoeff
  rw [filteredCoeff_succ_sum, (profile_eq_zero_iff H _).mpr hi, zero_sub, neg_nonpos]
  apply mul_nonneg (by linarith [(pathDelta_bounds hb).1] : 0 ≤ pathDelta b)
  exact add_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hb.1 _) (profile_nonneg H j))
    (mul_nonneg (pow_nonneg hb.1 _) (pathCorrection_nonneg (by omega) hb))

theorem pathCoeff_pos_at_cut {M : ℕ} {b : ℝ} {H : Word} (hp : 2 ≤ pathCut M b H) :
    0 < pathCoeff M b (some H) (pathCut M b H) := by
  have h : pathCut M b H ∈ cutCandidates M b H := Finset.max'_mem _ _
  simp only [cutCandidates, Finset.mem_insert, Finset.mem_filter] at h
  rcases h with h | h
  · omega
  · exact h.2.2

theorem pathCoeff_nonpos_after_cut {M : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {H : Word} {i : ℕ} (hi : pathCut M b H < i) : pathCoeff M b (some H) i ≤ 0 := by
  by_cases hw : H.sum < i
  · exact pathCoeff_nonpos_above_weight hM hb hw
  · by_contra! hpos
    have h : i ∈ cutCandidates M b H := by
      simp only [cutCandidates, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      exact Or.inr ⟨by omega, by have := one_le_pathCut M b H; omega, hpos⟩
    exact hi.not_ge (Finset.le_max' _ _ h)

theorem pathCoeff_pos_through_cut {M : ℕ} {b : ℝ} {H : Word}
    (hG : SmoothedOrder b (pathRate b) (pathCorrection M b) (some H))
    {i : ℕ} (hi : 2 ≤ i) (hp : i ≤ pathCut M b H) : 0 < pathCoeff M b (some H) i :=
  filteredCoeff_pos_before hG hi hp (pathCoeff_pos_at_cut (hi.trans hp))

/-- The negated tail `V`, zero through the cut. -/
def pathTail (M : ℕ) (b : ℝ) (H : Word) (i : ℕ) : ℝ :=
  if pathCut M b H < i then -pathCoeff M b (some H) i else 0

def pathTailSeries (M : ℕ) (b : ℝ) (H : Word) : PowerSeries ℝ := mk (pathTail M b H)

def pathChargeSeries (M : ℕ) (b : ℝ) (H : Word) : PowerSeries ℝ :=
  tiltFactor b * pathTailSeries M b H

/-- The tail difference `Z` at each degree, including degree zero. -/
def pathCharge (M : ℕ) (b : ℝ) (H : Word) (i : ℕ) : ℝ := coeff i (pathChargeSeries M b H)

@[simp] theorem coeff_pathTailSeries (M : ℕ) (b : ℝ) (H : Word) (i : ℕ) :
    coeff i (pathTailSeries M b H) = pathTail M b H i := coeff_mk _ _

theorem pathTailSeries_eq (M : ℕ) (b : ℝ) (H : Word) :
    pathTailSeries M b H = geomSeries b * pathChargeSeries M b H := by
  unfold pathChargeSeries
  rw [← mul_assoc, mul_comm (geomSeries b), tilt_geomSeries, one_mul]

theorem pathTail_nonneg {M : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1) (H : Word) (i : ℕ) :
    0 ≤ pathTail M b H i := by
  unfold pathTail
  split_ifs with hj
  · exact neg_nonneg.mpr (pathCoeff_nonpos_after_cut hM hb hj)
  · rfl

theorem pathCharge_succ (M : ℕ) (b : ℝ) (H : Word) (n : ℕ) :
    pathCharge M b H (n + 1) = pathTail M b H (n + 1) - b * pathTail M b H n := by
  simp [pathCharge, pathChargeSeries]

theorem pathCharge_first (M : ℕ) (b : ℝ) (H : Word) :
    pathCharge M b H (pathCut M b H + 1) = -pathCoeff M b (some H) (pathCut M b H + 1) := by
  rw [pathCharge_succ]
  simp [pathTail]

theorem pathCharge_after {M n : ℕ} {b : ℝ} {H : Word} (hp : pathCut M b H < n) :
    pathCharge M b H (n + 1) = pathRate b * profile (some H) n - profile (some H) (n + 1) := by
  rw [pathCharge_succ, pathTail, ite_eq_left (by omega), pathTail, ite_eq_left hp]
  unfold pathCoeff
  rw [filteredCoeff_step _ _ _ _ (by omega)]
  ring

theorem pathCharge_nonneg {M : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1) {H : Word}
    (hpost : SmoothedPost b (pathRate b) (pathCorrection M b) (some H)) (i : ℕ) :
    0 ≤ pathCharge M b H i := by
  cases i with
  | zero => simp [pathCharge, pathChargeSeries, pathTail]
  | succ n =>
      obtain hlt | heq | hgt := lt_trichotomy n (pathCut M b H)
      · rw [pathCharge_succ]
        simp [pathTail, show ¬ pathCut M b H < n + 1 by omega, show ¬ pathCut M b H < n by omega]
      · subst n
        rw [pathCharge_first, neg_nonneg]
        exact pathCoeff_nonpos_after_cut hM hb (Nat.lt_succ_self _)
      · rw [pathCharge_after hgt, sub_nonneg]
        have h₁ := one_le_pathCut M b H
        exact hpost n (by omega) (pathCoeff_nonpos_after_cut hM hb hgt)

/-- Coefficients of `L`, the smoothed gain without a correction on its own. -/
def pathGainCoeff (M : ℕ) (b : ℝ) (H : Word) (i : ℕ) : ℝ :=
  coeff i (smoothFactor b (pathRate b) * gain M H)

theorem pathGainCoeff_eq_diff {M : ℕ} (b : ℝ) {H : Word} (hH : Bounded M H) (i : ℕ) :
    pathGainCoeff M b H i = pathCoeff M b (some (H ++ [M])) i - pathCoeff M b (some H) i := by
  unfold pathGainCoeff pathCoeff filteredCoeff filteredSeries
  rw [gain_eq_append M H hH, mul_sub, map_sub, optionSeries_some, optionSeries_some]
  simp [mul_add]

/-- Prefix comparison gives nonnegative gain through the last positive rank. -/
theorem pathGainCoeff_nonneg_through_cut {M : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {X H : Word} (hL : LighterHypotheses X) (hPos : PositiveHost H) (hNonempty : H ≠ [])
    (hH : Bounded M H) (hw : (H ++ [M]).sum ≤ X.sum) {i : ℕ} (hi : i ≤ pathCut M b H) :
    0 ≤ pathGainCoeff M b H i := by
  have hU : PositiveHost (H ++ [M]) :=
    List.forall_mem_append.mpr ⟨hPos, by simp; omega⟩
  have hUB : Bounded M (H ++ [M]) :=
    List.forall_mem_append.mpr ⟨hH, by simp⟩
  have hprefix (T : Word) (hp : T <+: H ++ [M]) (hn : T ≠ H ++ [M]) :=
    hL.geometric T (hU.prefix hp) ((hU.prefix_sum_lt hp hn).trans_le hw)
      M hM (hUB.of_prefix hp) b hb
  rw [pathGainCoeff_eq_diff b hH, sub_nonneg]
  obtain rfl | rfl | h₂ : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
  · simp [pathCoeff]
  · simp [pathCoeff, filteredCoeff_one, profile_one (hPos.sum_pos hNonempty),
      profile_one (hU.sum_pos (by simp))]
  · have hp : H <+: H ++ [M] := List.prefix_append _ _
    have hn : H ≠ H ++ [M] := by simp
    have hpositive := pathCoeff_pos_through_cut (hprefix H hp hn) h₂ hi
    have hδ := pathDelta_bounds hb
    have hl : b ≤ pathRate b := by linarith only [show (13 : ℝ) / 20 ≤ pathRate b - b from hδ.1]
    have hm := filtered_positive_prefix hb.1 hl hδ.2 (pathCorrection_nonneg (by omega) hb)
      hU hprefix i hp (List.prefix_refl _)
    change max 0 (pathCoeff M b (some H) i) ≤ max 0 (pathCoeff M b (some (H ++ [M])) i) at hm
    rw [max_eq_right hpositive.le] at hm
    by_contra! hbad
    exact (max_lt_iff.mpr ⟨hpositive, hbad⟩).not_ge hm

end

end Vatter
