module

public import FixedPole

/-! Local forms of the two putative failures and the strictly lighter-host hypothesis. -/

@[expose] public section


namespace Vatter

open Set PowerSeries

/-- Positivity of every host capacity, independently of any ceiling bound. -/
def PositiveHost (T : Word) : Prop := ∀ a ∈ T, 0 < a

theorem PositiveHost.prefix {T U : Word} (hT : PositiveHost T) (hU : U <+: T) :
    PositiveHost U := fun a ha => hT a (hU.mem ha)

theorem PositiveHost.sum_pos {T : Word} (hT : PositiveHost T) (hn : T ≠ []) : 0 < T.sum := by
  cases T with
  | nil => contradiction
  | cons a S => exact Nat.add_pos_left (hT a (by simp)) _

theorem PositiveHost.prefix_sum_lt {T U : Word} (hT : PositiveHost T) (hU : U <+: T)
    (hne : U ≠ T) : U.sum < T.sum := by
  obtain ⟨Y, rfl⟩ := hU
  have hY : PositiveHost Y := fun a ha => hT a (List.mem_append.mpr (Or.inr ha))
  have hneY : Y ≠ [] := by rintro rfl; simp at hne
  rw [List.sum_append]
  exact Nat.lt_add_of_pos_right (hY.sum_pos hneY)

/-- The two assertions assumed on positive hosts of strictly smaller weight. -/
structure LighterHypotheses (X : Word) : Prop where
  ordinary : ∀ T : Word, PositiveHost T → T.sum < X.sum → OrdinaryCondition T
  geometric : ∀ T : Word, PositiveHost T → T.sum < X.sum →
    ∀ M : ℕ, 3 ≤ M → Bounded M T → ∀ b ∈ Icc (0 : ℝ) 1,
      SmoothedOrder b (pathRate b) (pathCorrection M b) (some T)

/-- Both kinds of failure have a nonpositive test followed by a strict increase. -/
structure FilterFailure (M : ℕ) (b : ℝ) (X : Word) (k : ℕ) : Prop where
  rank_ge_two : 2 ≤ k
  nonpos : pathCoeff M b (some X) k ≤ 0
  increase : pathCoeff M b (some X) k < pathCoeff M b (some X) (k + 1)

theorem geometric_filterFailure {M k : ℕ} {b : ℝ} {X : Word} (hk : 2 ≤ k)
    (h : pathCoeff M b (some X) k ≤ 0) (hnext : 0 < pathCoeff M b (some X) (k + 1)) :
    FilterFailure M b X k := ⟨hk, h, h.trans_lt hnext⟩

theorem geometric_failure_tilt_pos {M k : ℕ} {b l : ℝ} {X : Word} (hl : 0 ≤ l)
    (h : pathCoeff M b (some X) k ≤ 0) (hnext : 0 < pathCoeff M b (some X) (k + 1)) :
    0 < coeff (k + 1)
      (tiltFactor l * filteredSeries b (pathRate b) (pathCorrection M b) (some X)) := by
  rw [coeff_tilt_succ]
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hl h).trans_lt hnext)

/-- An actual failure of the ordinary determinant at middle degree `k`. -/
structure OrdinaryFailure (X : Word) (k : ℕ) : Prop where
  rank_ge_two : 2 ≤ k
  nonincrease : profile (some X) k ≤ profile (some X) (k - 1)
  determinant : profile (some X) k ^ 2 < profile (some X) (k - 1) * profile (some X) (k + 1)

noncomputable def ordinaryRatio (X : Word) (k : ℕ) : ℝ :=
  profile (some X) k / profile (some X) (k - 1)

theorem OrdinaryFailure.rank_pos {X : Word} {k : ℕ} (h : OrdinaryFailure X k) :
    0 < profile (some X) k := by
  by_contra! hzero
  have hz := le_antisymm hzero (profile_nonneg X k)
  have hs := (profile_eq_zero_iff X k).mp hz
  have hnext := (profile_eq_zero_iff X (k + 1)).mpr (by omega)
  have hd := h.determinant
  simp [hz, hnext] at hd

theorem OrdinaryFailure.ratio_bounds {X : Word} {k : ℕ} (h : OrdinaryFailure X k) :
    ordinaryRatio X k ∈ Ioc (0 : ℝ) 1 := by
  have hp := h.rank_pos.trans_le h.nonincrease
  exact ⟨div_pos h.rank_pos hp, (div_le_one hp).mpr h.nonincrease⟩

theorem OrdinaryFailure.next_above_ratio {X : Word} {k : ℕ} (h : OrdinaryFailure X k) :
    ordinaryRatio X k * profile (some X) k < profile (some X) (k + 1) := by
  have hp := h.rank_pos.trans_le h.nonincrease
  rw [ordinaryRatio, div_mul_eq_mul_div, ← pow_two, div_lt_iff₀ hp, mul_comm]
  exact h.determinant

theorem pathCoeff_zero_pole {M i : ℕ} (hi : 2 ≤ i) (W : Option Word) :
    pathCoeff M 0 W i = profile W i - profile W (i - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  unfold pathCoeff
  rw [filteredCoeff_step _ _ _ _ (by omega)]
  simp

theorem OrdinaryFailure.zero_path_nonpos {M k : ℕ} {X : Word} (h : OrdinaryFailure X k) :
    pathCoeff M 0 (some X) k ≤ 0 := by
  rw [pathCoeff_zero_pole h.rank_ge_two, sub_nonpos]
  exact h.nonincrease

theorem OrdinaryFailure.next_diff {M k : ℕ} {X : Word} (h : OrdinaryFailure X k) :
    ordinaryRatio X k * pathCoeff M 0 (some X) k < pathCoeff M 0 (some X) (k + 1) := by
  rw [pathCoeff_zero_pole h.rank_ge_two,
    pathCoeff_zero_pole (h.rank_ge_two.trans (Nat.le_succ k)), Nat.succ_sub_one]
  have heq : ordinaryRatio X k * profile (some X) (k - 1) = profile (some X) k :=
    div_mul_cancel₀ _ (h.rank_pos.trans_le h.nonincrease).ne'
  linarith only [h.next_above_ratio, heq]

theorem OrdinaryFailure.to_filter {M k : ℕ} {X : Word} (h : OrdinaryFailure X k) :
    FilterFailure M 0 X k := by
  refine ⟨h.rank_ge_two, h.zero_path_nonpos, ?_⟩
  exact (le_mul_of_le_one_left h.zero_path_nonpos h.ratio_bounds.2).trans_lt h.next_diff

/-- An ordinary failure allows all rates at least `ρ`, and all nonnegative rates if `ρ = 1`. -/
theorem OrdinaryFailure.tilt_pos {M k : ℕ} {X : Word} (h : OrdinaryFailure X k) {l : ℝ}
    (hl : ordinaryRatio X k ≤ l ∨ ordinaryRatio X k = 1 ∧ 0 ≤ l) :
    0 < coeff (k + 1)
      (tiltFactor l * filteredSeries 0 (pathRate 0) (pathCorrection M 0) (some X)) := by
  rw [coeff_tilt_succ]
  change 0 < pathCoeff M 0 (some X) (k + 1) - l * pathCoeff M 0 (some X) k
  apply sub_pos.mpr
  obtain hl | ⟨heq, _⟩ := hl
  · exact (mul_le_mul_of_nonpos_right hl h.zero_path_nonpos).trans_lt h.next_diff
  · have hzero : pathCoeff M 0 (some X) k = 0 := by
      rw [pathCoeff_zero_pole h.rank_ge_two, sub_eq_zero]
      exact (div_eq_one_iff_eq (h.rank_pos.trans_le h.nonincrease).ne').mp heq
    simpa [hzero] using h.next_diff (M := M)

end Vatter
