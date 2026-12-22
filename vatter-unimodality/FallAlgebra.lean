module

public import BinaryGaps
public import ConstantProfiles

/-!
# Algebra for the falling-rank comparison

The binary and general maximum steps use the same coefficientwise
nonnegativity lemmas.
-/

@[expose] public section


namespace Vatter

open PowerSeries

noncomputable def fallKernel : PowerSeries ℝ := C 2 - C 2 * X + X^2

noncomputable def fallSeries (H : Word) : PowerSeries ℝ := fallKernel * hostSeries H

/-- Coefficientwise nonnegativity of a real formal series. -/
def FallNonneg (P : PowerSeries ℝ) : Prop := ∀ n, 0 ≤ coeff n P

theorem FallNonneg.add {P Q : PowerSeries ℝ} (hp : FallNonneg P) (hq : FallNonneg Q) :
    FallNonneg (P+Q) := by
  intro n
  rw [map_add]
  exact add_nonneg (hp n) (hq n)

theorem FallNonneg.mul {P Q : PowerSeries ℝ} (hp : FallNonneg P) (hq : FallNonneg Q) :
    FallNonneg (P*Q) := by
  intro n
  rw [coeff_mul_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hq _)

theorem fallNonneg_C {a : ℝ} (h : 0 ≤ a) : FallNonneg (C a) := by
  intro n
  cases n <;> simp [h]

theorem fallNonneg_X_pow (i : ℕ) : FallNonneg ((X : PowerSeries ℝ)^i) := by
  intro n
  rw [coeff_X_pow]
  split_ifs <;> norm_num

theorem fallNonneg_interval (i : ℕ) : FallNonneg (intervalSeries i) := by
  intro n
  rw [coeff_intervalSeries]
  split_ifs <;> norm_num

theorem fallNonneg_host (H : Word) : FallNonneg (hostSeries H) :=
  fun n => by rw [coeff_hostSeries]; exact profile_nonneg H n

theorem fallNonneg_host_sub_one (H : Word) : FallNonneg (hostSeries H - 1) := by
  intro n
  rw [map_sub, coeff_hostSeries, coeff_one]
  cases n with
  | zero => simp
  | succ n => simpa using profile_nonneg H (n+1)

theorem fallNonneg_gain (M : ℕ) (H : Word) (hH : Bounded M H) :
    FallNonneg (gain M H) := by
  intro n
  rw [gain_eq_append M H hH, map_sub, coeff_hostSeries, coeff_hostSeries, sub_nonneg,
    profile_eq_card, profile_eq_card, Nat.cast_le]
  apply Finset.card_le_card
  intro U hU
  obtain ⟨hf, hw⟩ := mem_wordsOfWeight.mp hU
  exact mem_wordsOfWeight.mpr ⟨by simpa using fits_append hf (Fits.nil [M]), hw⟩

theorem coeff_X_mul_succ (F : PowerSeries ℝ) (n : ℕ) :
    coeff (n+1) (X*F) = coeff n F := by
  simpa only [pow_one] using coeff_X_pow_mul F 1 n

theorem coeff_fall_mul_zero (F : PowerSeries ℝ) :
    coeff 0 (fallKernel*F) = 2*coeff 0 F := by
  rw [fallKernel, add_mul, sub_mul, map_add, map_sub, coeff_C_mul, mul_assoc,
    coeff_C_mul, coeff_zero_X_mul, coeff_X_pow_mul', ite_eq_right (by omega : ¬2 ≤ 0)]
  ring

theorem coeff_fall_mul_one (F : PowerSeries ℝ) :
    coeff 1 (fallKernel*F) = 2*coeff 1 F - 2*coeff 0 F := by
  rw [fallKernel, add_mul, sub_mul, map_add, map_sub, coeff_C_mul, mul_assoc,
    coeff_C_mul, coeff_X_mul_succ F 0, coeff_X_pow_mul', ite_eq_right (by omega : ¬2 ≤ 1), add_zero]

theorem coeff_fall_mul (F : PowerSeries ℝ) (n : ℕ) :
    coeff (n+2) (fallKernel*F) = coeff n F - 2*(coeff (n+1) F - coeff (n+2) F) := by
  rw [fallKernel, add_mul, sub_mul, map_add, map_sub, coeff_C_mul, mul_assoc,
    coeff_C_mul, coeff_X_mul_succ F (n+1), coeff_X_pow_mul]
  ring

@[simp] theorem coeff_fallSeries_zero (H : Word) : coeff 0 (fallSeries H) = 2 := by
  simp [fallSeries, coeff_fall_mul_zero]

theorem coeff_fallSeries_one (H : Word) (h : 0 < H.sum) : coeff 1 (fallSeries H) = 0 := by
  simp [fallSeries, coeff_fall_mul_one, profile_one h]

theorem coeff_fallSeries (H : Word) (n : ℕ) :
    coeff (n+2) (fallSeries H) =
      profile (some H) n - 2*(profile (some H) (n+1)-profile (some H) (n+2)) := by
  simp only [fallSeries, coeff_fall_mul, coeff_hostSeries]

theorem coeff_fallSeries_zero_after (H : Word) {n : ℕ} (hn : H.sum+2 < n) :
    coeff n (fallSeries H) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i+2 := ⟨n-2, by omega⟩
  simp [coeff_fallSeries, (profile_eq_zero_iff H i).mpr (by omega),
    (profile_eq_zero_iff H (i+1)).mpr (by omega),
    (profile_eq_zero_iff H (i+2)).mpr (by omega)]

theorem profile_two_le_two (H : Word) (h : 0 < H.sum) : profile (some H) 2 ≤ 2 := by
  have hr' : profile (some H) 2 ≤ realRatio H 1 * profile (some H) 1 := by
    unfold profile realRatio
    exact_mod_cast rank_le_ratio_mul H 0
  rw [profile_one h, mul_one] at hr'
  exact hr'.trans (realRatio_le_two H 1)

private theorem not_constant_two_words {H : Word} (hpos : PositiveHost H)
    (hconst : ¬ ConstantProfile H) : Fits [2] H ∧ Fits [1,1] H := by
  have he : ¬ Bounded 1 H := fun h => hconst (constantProfile_of_units h)
  unfold Bounded at he
  push Not at he
  obtain ⟨a, ha, hlarge⟩ := he
  have h2 : Fits [2] H := fits_iff_sublist.mpr
    ⟨[a], List.singleton_sublist.mpr ha, .cons ⟨by decide, by omega⟩ .nil⟩
  cases H with
  | nil => exact (hconst constantProfile_empty).elim
  | cons b H =>
      cases H with
      | nil => exact (hconst (constantProfile_singleton b)).elim
      | cons c H =>
          exact ⟨h2, .take (by decide) (hpos b (by simp)) <|
            .take (by decide) (hpos c (by simp)) (.nil _)⟩

theorem profile_two_nonconstant {H : Word} (hpos : PositiveHost H)
    (hconst : ¬ ConstantProfile H) : profile (some H) 2 = 2 := by
  have hn : H ≠ [] := fun he => hconst (he ▸ constantProfile_empty)
  apply le_antisymm (profile_two_le_two H (hpos.sum_pos hn))
  obtain ⟨h2, h11⟩ := not_constant_two_words hpos hconst
  rw [profile_eq_card]
  have hsub : ({[2], [1,1]} : Finset Word) ⊆ wordsOfWeight H 2 := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact mem_wordsOfWeight.mpr ⟨h2, rfl⟩
    · rw [Finset.mem_singleton] at hU
      subst U
      exact mem_wordsOfWeight.mpr ⟨h11, rfl⟩
  have hh := Finset.card_le_card hsub
  have hs : ({[2], [1,1]} : Finset Word).card = 2 := by decide
  rw [hs] at hh
  exact_mod_cast hh

theorem coeff_fallSeries_two_le (H : Word) (h : 0 < H.sum) : coeff 2 (fallSeries H) ≤ 3 := by
  change coeff (0+2) (fallSeries H) ≤ _
  rw [coeff_fallSeries, profile_zero, profile_one h]
  linarith only [profile_two_le_two H h]

theorem coeff_fallSeries_two_nonconstant {H : Word} (hpos : PositiveHost H)
    (hconst : ¬ ConstantProfile H) : coeff 2 (fallSeries H) = 3 := by
  have hn : H ≠ [] := fun he => hconst (he ▸ constantProfile_empty)
  change coeff (0+2) (fallSeries H) = _
  rw [coeff_fallSeries, profile_zero, profile_one (hpos.sum_pos hn),
    profile_two_nonconstant hpos hconst]
  norm_num

noncomputable def fallMaximumExtra (M : ℕ) : PowerSeries ℝ :=
  X^2 + C 2 * (X^2 * intervalSeries (M-1))

theorem fallMaximumExtra_nonneg (M : ℕ) : FallNonneg (fallMaximumExtra M) :=
  (fallNonneg_X_pow _).add ((fallNonneg_C (by norm_num)).mul
    ((fallNonneg_X_pow _).mul (fallNonneg_interval _)))

private theorem kernel_succ_interval (M : ℕ) : kernel M = X * intervalSeries M - 1 := by
  simp [kernel, intervalSeries, Finset.mul_sum, pow_succ']

private theorem fallKernel_plus_kernel (M : ℕ) (h : 1 ≤ M) :
    fallKernel + C 2 * kernel M = fallMaximumExtra M := by
  rw [kernel_succ_interval, show M = (M-1)+1 by omega, intervalSeries_succ]
  unfold fallKernel fallMaximumExtra
  rw [show M-1+1-1 = M-1 by omega]
  ring_nf

theorem fall_split_first (M : ℕ) (H Y : Word) (hM : 1 ≤ M)
    (hH : Bounded M H) (hY : Bounded M Y) :
    fallSeries (H ++ M :: Y) =
      C 2 + fallMaximumExtra M * hostSeries Y + (fallSeries H - C 2) * gain M Y := by
  rw [← fallKernel_plus_kernel M hM]
  unfold fallSeries
  rw [maximum_split_other M H Y hH hY]
  unfold gain
  ring

theorem fall_split_second (M : ℕ) (H Y : Word) (hH : Bounded M H) (hY : Bounded M Y) :
    fallSeries (H ++ M :: Y) =
      fallSeries (H ++ [M]) + (fallKernel * gain M H) * (hostSeries Y - 1) := by
  unfold fallSeries
  rw [maximum_split M H Y hH hY, show H ++ [M] = H ++ M :: [] by rfl,
    maximum_split M H [] hH (by simp [Bounded]), hostSeries_empty]
  ring

theorem FallNonneg.join_left {M : ℕ} {H Y : Word} (h : FallNonneg (fallSeries H))
    (hM : 1 ≤ M) (hH : Bounded M H) (hY : Bounded M Y) :
    FallNonneg (fallSeries (H ++ M :: Y)) := by
  rw [fall_split_first M H Y hM hH hY]
  have hc : FallNonneg (fallSeries H - C 2) := by
    intro i
    rw [map_sub]
    cases i with
    | zero => simp
    | succ i => simpa using h (i+1)
  exact ((fallNonneg_C (by norm_num)).add
    ((fallMaximumExtra_nonneg M).mul (fallNonneg_host Y))).add
      (hc.mul (fallNonneg_gain M Y hY))

theorem FallNonneg.join_via_gain {M : ℕ} {H Y : Word}
    (h : FallNonneg (fallSeries (H ++ [M])))
    (hg : FallNonneg (fallKernel * gain M H)) (hH : Bounded M H) (hY : Bounded M Y) :
    FallNonneg (fallSeries (H ++ M :: Y)) := by
  rw [fall_split_second M H Y hH hY]
  exact h.add (hg.mul (fallNonneg_host_sub_one Y))

theorem fall_snoc (M : ℕ) (H : Word) (hH : Bounded M H) :
    fallSeries (H ++ [M]) = fallKernel + X * (intervalSeries M * fallSeries H) := by
  unfold fallSeries
  rw [show H ++ [M] = H ++ M :: [] by rfl,
    maximum_split M H [] hH (by simp [Bounded]), hostSeries_empty, gain, kernel_succ_interval]
  ring

theorem fall_gain_eq_sub (M : ℕ) (H : Word) (hH : Bounded M H) :
    fallKernel * gain M H = fallSeries (H ++ [M]) - fallSeries H := by
  rw [gain_eq_append M H hH, mul_sub]
  rfl

theorem fall_binary_join (H : Word) (g : ℕ) (h : IsBinary H) :
    fallSeries (H ++ 2 :: unitHost g) =
      fallKernel * intervalSeries (g+1) + X^(g+1)*fallSeries H +
        X^2*(intervalSeries (g+1)*fallSeries H) := by
  unfold fallSeries
  rw [binary_join H g h]
  ring

end Vatter
