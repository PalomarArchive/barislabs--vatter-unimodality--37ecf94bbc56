module

public import LowGain

/-! Positive and nonpositive segments of the ordinary tilted ranks. -/

@[expose] public section


namespace Vatter

open Set PowerSeries
noncomputable section

theorem tiltedRank_eq_filtered_zero (r : ℝ) (Y : Word) (i : ℕ) :
    tiltedRank r Y i = filteredCoeff 0 r 0 (some Y) i := by
  simp [tiltedRank, tiltedHost, filteredCoeff, filteredSeries, smoothFactor_zero_pole]

theorem ordinary_tilt_nonpos_step {Y : Word} (hO : OrdinaryCondition Y) {r : ℝ} (hr : r ≤ 1)
    {i : ℕ} (hi : 2 ≤ i) (hn : tiltedRank r Y i ≤ 0) : tiltedRank r Y (i + 1) ≤ 0 := by
  rw [tiltedRank_of_pos r Y (by omega), sub_nonpos] at hn ⊢
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  exact ordinary_step_at_most_one hO hr n hn

theorem ordinary_tilt_nonpos_after {Y : Word} (hO : OrdinaryCondition Y) {r : ℝ} (hr : r ≤ 1)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hn : tiltedRank r Y i ≤ 0) : tiltedRank r Y j ≤ 0 :=
  nonpos_after_of_step (fun _ h hh => ordinary_tilt_nonpos_step hO hr h hh) hi hij hn

theorem ordinary_tilt_pos_before {Y : Word} (hO : OrdinaryCondition Y) {r : ℝ} (hr : r ≤ 1)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hp : 0 < tiltedRank r Y j) : 0 < tiltedRank r Y i :=
  lt_of_not_ge fun hn => hp.not_ge (ordinary_tilt_nonpos_after hO hr hi hij hn)

theorem ordinary_tilt_smoothedOrder {Y : Word} (hO : OrdinaryCondition Y) {r : ℝ} (hr : r ≤ 1) :
    SmoothedOrder 0 r 0 (some Y) := by
  intro i hi hn
  rw [← tiltedRank_eq_filtered_zero] at hn ⊢
  exact ordinary_tilt_nonpos_step hO hr hi hn

theorem tiltedRank_one_pos {Y : Word} (hY : 0 < Y.sum) {r : ℝ} (hr : r < 1) :
    0 < tiltedRank r Y 1 := by
  rw [tiltedRank_of_pos r Y (by decide), Nat.sub_self, profile_zero, profile_one hY, mul_one]
  exact sub_pos.mpr hr

theorem tiltedRank_nonpos_above_weight {Y : Word} {r : ℝ} (hr : 0 ≤ r) {j : ℕ}
    (hj : Y.sum < j) : tiltedRank r Y j ≤ 0 := by
  rw [tiltedRank_of_pos r Y (by omega), (profile_eq_zero_iff Y _).mpr hj, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg hr (profile_nonneg Y _))

private def ordinaryCutSet (r : ℝ) (Y : Word) : Finset ℕ := by
  classical
  exact insert 1 ((Finset.range (Y.sum + 1)).filter fun j => 0 < tiltedRank r Y j)

private theorem one_mem_ordinaryCutSet (r : ℝ) (Y : Word) : 1 ∈ ordinaryCutSet r Y := by
  simp [ordinaryCutSet]

/-- The last positive raw rank, with a harmless default of one. -/
@[no_expose] def ordinaryTiltCut (r : ℝ) (Y : Word) : ℕ :=
  (ordinaryCutSet r Y).max' ⟨1, one_mem_ordinaryCutSet r Y⟩

theorem one_le_ordinaryTiltCut (r : ℝ) (Y : Word) : 1 ≤ ordinaryTiltCut r Y :=
  Finset.le_max' _ _ (one_mem_ordinaryCutSet r Y)

theorem tiltedRank_pos_through_ordinaryCut {Y : Word} (hY : 0 < Y.sum) (hO : OrdinaryCondition Y)
    {r : ℝ} (hr : r < 1) {i : ℕ} (hi : i ≤ ordinaryTiltCut r Y) : 0 < tiltedRank r Y i := by
  by_cases hi₀ : i = 0
  · simp [hi₀]
  by_cases hi₁ : i = 1
  · simpa only [hi₁] using tiltedRank_one_pos hY hr
  have hc : ordinaryTiltCut r Y ∈ ordinaryCutSet r Y := Finset.max'_mem _ _
  simp only [ordinaryCutSet, Finset.mem_insert, Finset.mem_filter] at hc
  obtain h | ⟨_, h⟩ := hc
  · omega
  · exact ordinary_tilt_pos_before hO hr.le (by omega) hi h

theorem tiltedRank_nonpos_after_ordinaryCut {Y : Word} {r : ℝ} (hr : 0 ≤ r) {i : ℕ}
    (hi : ordinaryTiltCut r Y < i) : tiltedRank r Y i ≤ 0 := by
  by_cases hw : Y.sum < i
  · exact tiltedRank_nonpos_above_weight hr hw
  · by_contra! hpos
    have h : i ∈ ordinaryCutSet r Y := by
      simp only [ordinaryCutSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      exact Or.inr ⟨by omega, hpos⟩
    exact hi.not_ge (Finset.le_max' _ _ h)

/-- A terminal raw window clips only its unavailable negative ranks. -/
def rawTerminalWindow (Y : Word) (r : ℝ) (j d : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (min d (j + 1)), tiltedRank r Y (j - s)

theorem rawTerminalWindow_shorten_nonpos {Y : Word} {r : ℝ} {j d M h : ℕ} (hd : d ≤ M)
    (hpos : ∀ i ≤ h, 0 ≤ tiltedRank r Y i) (hneg : ∀ i > h, tiltedRank r Y i ≤ 0)
    (hn : rawTerminalWindow Y r j M ≤ 0) : rawTerminalWindow Y r j d ≤ 0 := by
  unfold rawTerminalWindow at hn ⊢
  by_cases hfront : j + 1 ≤ h + min d (j + 1)
  · have hsub := Finset.range_mono (min_le_min_right (j + 1) hd)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s hs hn =>
      hpos _ (by have := Finset.mem_range.mp hs
                 have hh : min d (j + 1) ≤ s := not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
                 omega))).trans hn
  · apply Finset.sum_nonpos
    intro s hs
    exact hneg _ (by have := Finset.mem_range.mp hs; omega)

theorem appliedGainCoeff_zero_pole (M : ℕ) (r : ℝ) (Y : Word) (i : ℕ) :
    appliedGainCoeff M 0 r Y i = coeff i (tiltFactor r * gain M Y) := by
  rw [appliedGainCoeff, smoothFactor_zero_pole]

/-- Raw prefix gain comparison, with the nonempty arm positive at this degree. -/
theorem ordinary_gain_nonneg_of_pos {M i : ℕ} (hM : 0 < M) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1)
    {X Y : Word} (hL : LighterHypotheses X) (hYp : PositiveHost Y) (hY : Bounded M Y)
    (hw : (Y ++ [M]).sum ≤ X.sum) (hpos : 0 < tiltedRank r Y i) :
    0 ≤ coeff i (tiltFactor r * gain M Y) := by
  have hPos : PositiveHost (Y ++ [M]) := positive_max_split hM hYp (by simp [PositiveHost])
  have hG (P : Word) (hp : P <+: Y ++ [M]) (hne : P ≠ Y ++ [M]) :=
    ordinary_tilt_smoothedOrder
      (hL.ordinary P (hPos.prefix hp) ((hPos.prefix_sum_lt hp hne).trans_le hw)) hr
  rw [← appliedGainCoeff_zero_pole]
  exact appliedGainCoeff_nonneg_of_prefix_positive le_rfl hr₀ (by simpa using hr)
    le_rfl hY hPos hG (Or.inl (by rwa [← tiltedRank_eq_filtered_zero]))

theorem ordinary_gain_coeff_of_preceding_window {M i : ℕ} (hi : 2 ≤ i) (Y : Word) (r : ℝ) :
    coeff i (tiltFactor r * gain M Y) = rawTerminalWindow Y r (i - 1) M - tiltedRank r Y i := by
  let B := tiltedHost r Y
  have he : tiltFactor r * gain M Y = tiltFactor r + (∑ d ∈ Finset.range M, X^(d+1) * B) - B := by
    have hs : (∑ d ∈ Finset.range M, X ^ (d + 1) * B) = B * ∑ d ∈ Finset.range M, X ^ (d + 1) := by
      rw [mul_comm B, Finset.sum_mul]
    rw [hs]
    unfold gain kernel B tiltedHost
    ring
  have hi' : 0 < i := by omega
  have hD : coeff i (tiltFactor r) = 0 := by
    unfold tiltFactor
    rw [map_sub, coeff_one, ite_eq_right hi'.ne', coeff_C_mul, coeff_X, ite_eq_right (by omega : i ≠ 1),
      mul_zero, sub_zero]
  rw [he, map_sub, map_add, hD, zero_add, map_sum]
  unfold rawTerminalWindow
  rw [show i - 1 + 1 = i by omega, ← Finset.sum_subset (Finset.range_mono (min_le_left M i))]
  · congr 1
    apply Finset.sum_congr rfl
    intro d hd
    have h := Finset.mem_range.mp hd
    rw [coeff_X_pow_mul', ite_eq_left (by omega), show i - (d + 1) = i - 1 - d by omega]
    rfl
  · intro d hd hn
    have h := Finset.mem_range.mp hd
    have h' : min M i ≤ d := not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    simp [coeff_X_pow_mul', show ¬d + 1 ≤ i by omega]

end

end Vatter
