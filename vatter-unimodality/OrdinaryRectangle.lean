module

public import ChangedCuts

/-! The changed-cuts double tilt, with both boundaries clipped at degree zero. -/

@[expose] public section


namespace Vatter

open PowerSeries
noncomputable section

/-- The finite kernel rectangle with no assumption that a cut exceeds the kernel degree. -/
theorem coeff_kernel_rectangle_guarded (M u v : ℕ) (A B : PowerSeries ℝ) :
    coeff (u + v + 1) (through B v * (kernel M * through A u)) =
      ∑ i ∈ Finset.range (u + 1), coeff i A *
        ∑ s ∈ Finset.range (min (M - (u - i)) (v + 1)), coeff (v - s) B := by
  rw [coeff_through_mul_reverse, mul_comm (kernel M) (through A u)]
  have hc (s : ℕ) : coeff (u + 1 + s) (through A u * kernel M) =
      ∑ i ∈ Finset.range (u + 1), coeff i A * coeff (u + 1 + s - i) (kernel M) :=
    coeff_through_mul_range _ _ (by omega)
  simp only [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hiu : i ≤ u := by have := Finset.mem_range.mp hi; omega
  rw [← Finset.sum_subset (Finset.range_mono (min_le_right _ (v + 1)))]
  · apply Finset.sum_congr rfl
    intro s hs
    have h := (Finset.mem_range.mp hs).trans_le (min_le_left _ _)
    rw [coeff_kernel_of_pos M (by omega), ite_eq_left (by omega), mul_one, mul_comm]
  · intro s hs hn
    have hsv := Finset.mem_range.mp hs
    have h : min (M - (u - i)) (v + 1) ≤ s := not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    rw [coeff_kernel_of_pos M (by omega), ite_eq_right (by omega), mul_zero, mul_zero]

private theorem coeff_tiltFactor_ge_two {j : ℕ} (hj : 2 ≤ j) (r : ℝ) :
    coeff j (tiltFactor r) = 0 := by
  unfold tiltFactor
  rw [map_sub, coeff_one, ite_eq_right (by omega : j ≠ 0), coeff_C_mul, coeff_X,
    ite_eq_right (by omega : j ≠ 1), mul_zero, sub_zero]

theorem ordinary_double_tilt (M : ℕ) {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y)
    (μ r : ℝ) : tiltFactor μ * tiltFactor r * hostSeries (H ++ M :: Y) =
      tiltFactor r * tiltedHost μ H + tiltFactor μ * tiltedHost r Y +
        kernel M * tiltedHost μ H * tiltedHost r Y := by
  rw [maximum_split M H Y hH hY]
  unfold tiltedHost gain
  ring

/-- The two changed outer tails and the clipped rectangle make the double tilt nonpositive. -/
theorem ordinary_double_rectangle_nonpos {M u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y) (μ r : ℝ)
    (hApos : ∀ i ≤ u, 0 ≤ tiltedRank μ H i) (hAneg : ∀ i > u, tiltedRank μ H i ≤ 0)
    (hBneg : ∀ j > v, tiltedRank r Y j ≤ 0)
    (hLH : ∀ i ≤ u, 0 ≤ coeff i (tiltFactor μ * gain M H))
    (hRY : ∀ j ≤ v, 0 ≤ coeff j (tiltFactor r * gain M Y))
    (hwin : ∀ d ≤ M, rawTerminalWindow Y r v d ≤ 0) :
    coeff (u + v + 1) (tiltFactor μ * tiltFactor r * hostSeries (H ++ M :: Y)) ≤ 0 := by
  rw [ordinary_double_tilt M hH hY, rectangle_coeff_split _ _ _ _ _ u v hv]
  have hR : tiltFactor r + kernel M * tiltedHost r Y = tiltFactor r * gain M Y := by
    unfold tiltedHost gain
    ring
  have hL : tiltFactor μ + kernel M * tiltedHost μ H = tiltFactor μ * gain M H := by
    unfold tiltedHost gain
    ring
  rw [hR, hL]
  apply add_nonpos
  · apply add_nonpos
    · exact coeff_tail_mul_nonpos hAneg hRY
    · rw [add_comm u v]
      exact coeff_tail_mul_nonpos hBneg hLH
  · rw [mul_add, map_add, coeff_through_mul_reverse, coeff_kernel_rectangle_guarded]
    have hzero : (∑ s ∈ Finset.range (v + 1), coeff (v - s) (tiltedHost r Y) *
        coeff (u + 1 + s) (tiltFactor μ)) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      rw [coeff_tiltFactor_ge_two (by omega), mul_zero]
    rw [hzero, zero_add]
    apply Finset.sum_nonpos
    intro i hi
    have hiu : i ≤ u := by have := Finset.mem_range.mp hi; omega
    exact mul_nonpos_of_nonneg_of_nonpos (hApos i hiu) (hwin (M - (u - i)) (by omega))

/-- Section 4.3 eliminates the small-rate ordinary case left by the first cuts. -/
theorem ordinary_failure_changed_cuts {M v k : ℕ} (hM : 3 ≤ M) (hv : M < v) {X H Y : Word}
    (hL : LighterHypotheses X) (hHp : PositiveHost H) (hYp : PositiveHost Y)
    (hH : Bounded M H) (hY : Bounded M Y) (hH₁ : 0 < H.sum) (hY₁ : 0 < Y.sum)
    (hw : (H ++ M :: Y).sum ≤ X.sum) (hk : pathCut M 0 H + v = k)
    (hF : OrdinaryFailure (H ++ M :: Y) k)
    (hrate : rectangleRate M 0 (pathCut M 0 H) Y v < ordinaryRatio (H ++ M :: Y) k)
    (hr : ordinaryRatio (H ++ M :: Y) k < 1) : False := by
  let r := ordinaryRatio (H ++ M :: Y) k
  have hwit := (witnessRate_le_rectangleRate M 0 (pathCut M 0 H) Y v).trans hrate.le
  have hwYM : (Y ++ [M]).sum ≤ X.sum := by simp at hw ⊢; omega
  have hwHM : (H ++ [M]).sum ≤ X.sum := by simp at hw ⊢; omega
  obtain ⟨c, hc, hcv, hBneg, hRY, hwin⟩ :=
    choose_ordinary_right_cut (by omega : 0 < M) hv hL hYp hY hY₁ hwYM hF.ratio_bounds.1.le hr hwit
  let u := k - c
  have hu : pathCut M 0 H ≤ u := by dsimp [u]; omega
  have hu₀ := (one_le_pathCut M 0 H).trans hu
  have hsum : u + c = k := by dsimp [u]; omega
  obtain ⟨hApos, hAneg, hLH⟩ := changed_ordinary_left_cut hM hL hHp hH hH₁ hwHM hu
  have hn := ordinary_double_rectangle_nonpos (by omega : 0 < u) hc hH hY
    (changedLeftRate H u) r hApos hAneg hBneg hLH hRY hwin
  rw [hsum, mul_assoc, coeff_tilt_succ] at hn
  change tiltedRank r (H ++ M :: Y) (k + 1) - changedLeftRate H u *
    tiltedRank r (H ++ M :: Y) k ≤ 0 at hn
  have hz : tiltedRank r (H ++ M :: Y) k = 0 := by
    rw [tiltedRank_of_pos r _ (by have := hF.rank_ge_two; omega), sub_eq_zero]
    exact (div_mul_cancel₀ _ (hF.rank_pos.trans_le hF.nonincrease).ne').symm
  rw [hz, mul_zero, sub_zero, tiltedRank_of_pos r _ (Nat.succ_pos _), Nat.succ_sub_one, sub_nonpos]
    at hn
  exact hF.next_above_ratio.not_ge hn

end

end Vatter
