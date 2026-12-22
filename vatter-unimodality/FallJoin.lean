module

public import FallShapes

/-!
# Joining a losing vector through a maximum

The long binary gap pays the translated loss with three adjacent terms.
For a maximum at least three, an interval of length M pays the entire
filtered prefix.
-/

@[expose] public section


namespace Vatter

open PowerSeries

theorem hostSeries_swap_max (M : ℕ) (H Y : Word) (hH : Bounded M H) (hY : Bounded M Y) :
    hostSeries (H ++ M :: Y) = hostSeries (Y ++ M :: H) := by
  rw [maximum_split_other M H Y hH hY, maximum_split M Y H hY hH]

theorem fallSeries_gap_perm {a b : List ℕ} (h : a.Perm b) :
    fallSeries (gapHost a) = fallSeries (gapHost b) := by
  rw [fallSeries, fallSeries, gap_series_perm h]

theorem unitHost_sum (g : ℕ) : (unitHost g).sum = g := by simp [unitHost]

theorem unitHost_const (g : ℕ) : ConstantProfile (unitHost g) := by
  apply constantProfile_of_units
  intro a ha
  rw [List.eq_of_mem_replicate ha]

private theorem fall_unit_at_loss (g : ℕ) (hg : 1 ≤ g) :
    coeff (g+1) (fallKernel * intervalSeries (g+1)) = -1 := by
  have h := coeff_fall_mul (intervalSeries (g+1)) (g-1)
  rw [show g-1+2 = g+1 by omega] at h
  rw [h]
  simp only [coeff_intervalSeries, ite_eq_left (by omega : g-1 < g+1),
    ite_eq_left (by omega : g-1+1 < g+1), lt_self_iff_false, ite_false]
  norm_num

private theorem fall_unit_nonneg_off (g : ℕ) (hg : 1 ≤ g) {n : ℕ} (hn : n ≠ g+1) :
    0 ≤ coeff n (fallKernel * intervalSeries (g+1)) := by
  rw [← hostSeries_unit]
  have h := constant_shape (unitHost_const g) (by rw [unitHost_sum]; omega)
  exact h.nonneg_except n (by simpa only [unitHost_sum] using hn)

theorem FallShape.binary_join_long {H : Word} {s g : ℕ}
    (h : FallShape (fallSeries H) H.sum s) (hH : IsBinary H)
    (hw : 2 ≤ H.sum) (hg : 2 ≤ g) :
    FallNonneg (fallSeries (H ++ 2 :: unitHost g)) := by
  let F := fallSeries H
  have hshift : FallNonneg (X^2*(intervalSeries (g+1)*F)) :=
    (fallNonneg_X_pow _).mul (h.long_windows (by omega))
  intro n
  rw [fall_binary_join H g hH, map_add, map_add, coeff_X_pow_mul']
  change 0 ≤ coeff n (fallKernel * intervalSeries (g+1)) +
    (if g+1 ≤ n then coeff (n-(g+1)) F else 0) + coeff n (X^2*(intervalSeries (g+1)*F))
  by_cases hn : n = g+1
  · subst n
    rw [fall_unit_at_loss g (by omega), ite_eq_left le_rfl, Nat.sub_self, coeff_fallSeries_zero]
    linarith only [hshift (g+1)]
  have hunit := fall_unit_nonneg_off g (by omega) hn
  by_cases hs : n = g+1+s
  · subst n
    rw [ite_eq_left (by omega : g+1 ≤ g+1+s), Nat.add_sub_cancel_left]
    have hwn : -coeff s F ≤ coeff (g+1+s) (X^2*(intervalSeries (g+1)*F)) := by
      rw [show g+1+s = (g+s-1)+2 by omega, coeff_X_pow_mul]
      have hh : coeff (s+1) (intervalSeries 3*F) ≤
          coeff (g+s-1) (intervalSeries (g+1)*F) := by
        rw [coeff_interval_window, show s+1+1-3 = s-1 by have := h.loss_ge_two; omega]
        apply coeff_interval_window_subset F (by have := h.loss_ge_two; omega) (by omega)
        intro i _ hi
        apply h.nonneg_except i
        intro he
        subst i
        exact hi (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      apply (h.adjacent_pay hw).trans
      simpa only [coeff_interval_three, prevCoeff, ite_eq_left (by omega : (0 : ℕ) ≤ s+1),
        ite_eq_left (by omega : (1 : ℕ) ≤ s+1), ite_eq_left (by have := h.loss_ge_two; omega :
          (2 : ℕ) ≤ s+1), Nat.sub_zero, Nat.add_sub_cancel,
        show s+1-2 = s-1 by have := h.loss_ge_two; omega, add_comm, add_left_comm] using hh
    linarith only [hunit, hwn]
  have hnshift : 0 ≤ (if g+1 ≤ n then coeff (n-(g+1)) F else 0) := by
    split_ifs with he
    · exact h.nonneg_except _ (by omega)
    · norm_num
  exact add_nonneg (add_nonneg hunit hnshift) (hshift n)

theorem fall_snoc_at_high (M : ℕ) (H : Word) (hH : Bounded M H) (n : ℕ) (hn : 3 ≤ n) :
    coeff n (fallSeries (H ++ [M])) = coeff (n-1) (intervalSeries M*fallSeries H) := by
  rw [fall_snoc M H hH, map_add]
  have hb : coeff n fallKernel = 0 := by
    obtain ⟨i, rfl⟩ : ∃ i, n = i+2 := ⟨n-2, by omega⟩
    rw [← mul_one fallKernel, coeff_fall_mul]
    simp [coeff_one, show i ≠ 0 by omega]
  rw [hb, zero_add]
  obtain ⟨i, rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
  rw [coeff_X_mul_succ, Nat.add_sub_cancel]

private theorem fall_snoc_initial (M : ℕ) (H : Word) (hM : 2 ≤ M)
    (hp : 0 < H.sum) (hH : Bounded M H) :
    coeff 0 (fallSeries (H ++ [M])) = 2 ∧
      coeff 1 (fallSeries (H ++ [M])) = 0 ∧
      coeff 2 (fallSeries (H ++ [M])) = 3 := by
  refine ⟨coeff_fallSeries_zero _, coeff_fallSeries_one _ (by simp [List.sum_append]; omega), ?_⟩
  rw [fall_snoc M H hH, map_add, coeff_X_mul_succ _ 1, coeff_interval_window]
  have hb : coeff 2 fallKernel = 1 := by
    change coeff (0+2) fallKernel = 1
    rw [← mul_one fallKernel, coeff_fall_mul]
    norm_num [coeff_one]
  rw [hb, show 1+1-M = 0 by omega]
  have hI : (Finset.Icc (0 : ℕ) 1) = {0,1} := by decide
  rw [hI, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), coeff_fallSeries_zero,
    coeff_fallSeries_one H hp]
  norm_num

theorem FallShape.snoc_nonneg {H : Word} {s M : ℕ} (h : FallShape (fallSeries H) H.sum s)
    (hM : 3 ≤ M) (hp : 0 < H.sum) (hH : Bounded M H) :
    FallNonneg (fallSeries (H ++ [M])) := by
  intro n
  by_cases hn : 3 ≤ n
  · rw [fall_snoc_at_high M H hH n hn]
    exact h.long_windows hM _
  · obtain ⟨h₀, h₁, h₂⟩ := fall_snoc_initial M H (by omega) hp hH
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    all_goals simp [h₀, h₁, h₂]

theorem FallShape.gain_nonneg {H : Word} {s M : ℕ} (h : FallShape (fallSeries H) H.sum s)
    (hM : 3 ≤ M) (hp : 0 < H.sum) (hH : Bounded M H)
    (hgood : 4 ≤ M ∨ H.sum ≠ 2) : FallNonneg (fallKernel * gain M H) := by
  intro n
  rw [fall_gain_eq_sub M H hH, map_sub, sub_nonneg]
  by_cases hn : 3 ≤ n
  · by_cases hout : H.sum+2 < n
    · rw [coeff_fallSeries_zero_after H hout]
      exact h.snoc_nonneg hM hp hH n
    · rw [fall_snoc_at_high M H hH n hn]
      have hdom := h.three_dom n hn
      have hloss := h.loss_after
      have hsum : coeff (n-1) (intervalSeries 3*fallSeries H) ≤
          coeff (n-1) (intervalSeries M*fallSeries H) := by
        rw [coeff_interval_window]
        apply coeff_interval_window_subset _ (by omega) le_rfl
        intro i hi hnot
        have hi' := Finset.mem_Icc.mp hi
        rw [Finset.mem_Icc] at hnot
        exact h.nonneg_except i (by omega)
      have hsum' : coeff (n-1) (intervalSeries 3*fallSeries H) =
          coeff (n-1) (fallSeries H) + coeff (n-2) (fallSeries H) + coeff (n-3) (fallSeries H) := by
        rw [coeff_interval_three]
        simp [prevCoeff, ite_eq_left (by omega : 1 ≤ n-1), ite_eq_left (by omega : 2 ≤ n-1),
          show n-1-1 = n-2 by omega, show n-1-2 = n-3 by omega]
      by_cases hbad : H.sum = 2 ∧ n = 4
      · obtain ⟨hw, rfl⟩ := hbad
        have hM4 := hgood.resolve_right (fun h => h hw)
        rw [coeff_interval_window, show 4-1+1-M = 0 by omega]
        rw [ite_eq_left ⟨hw, rfl⟩] at hdom
        have he : Finset.Icc (0 : ℕ) (4-1) = insert 0 (Finset.Icc 1 3) := by decide
        have hb : coeff (4-1) (intervalSeries 3*fallSeries H) =
            ∑ i ∈ Finset.Icc 1 3, coeff i (fallSeries H) := by
          rw [coeff_interval_window]
        rw [he, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 3),
          coeff_fallSeries_zero, ← hb, hsum']
        linarith only [hdom]
      · rw [ite_eq_right hbad, add_zero] at hdom
        rw [hsum'] at hsum
        exact hdom.trans hsum
  · obtain ⟨h₀, h₁, h₂⟩ := fall_snoc_initial M H (by omega) hp hH
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · rw [h₀, coeff_fallSeries_zero]
    · rw [h₁, coeff_fallSeries_one H hp]
    · rw [h₂]
      exact coeff_fallSeries_two_le H hp

theorem fall_double_constant_two (H Y : Word) (hH : ConstantProfile H) (hY : ConstantProfile Y)
    (hh : H.sum = 2) (hy : Y.sum = 2) (hbH : Bounded 3 H) (hbY : Bounded 3 Y) :
    FallNonneg (fallSeries (H ++ 3 :: Y)) := by
  have he : fallSeries (H ++ 3 :: Y) = vectorSeries [2,0,3,5,6,4,0,2,1,1] := by
    rw [fallSeries, maximum_split 3 H Y hbH hbY, gain, hostSeries_of_constant hH,
      hostSeries_of_constant hY, hh, hy]
    norm_num [intervalSeries, kernel, Finset.sum_range_succ, fallKernel, map_ofNat]
    ring
  rw [he]
  exact vector_nonnegative _ (by decide)

end Vatter
