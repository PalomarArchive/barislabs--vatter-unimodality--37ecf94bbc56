module

public import FilterPost
public import PoleChange

/-! Lowering the comparison rate at a fixed pole on a lighter host. -/

@[expose] public section


namespace Vatter

open Set

/-- At rates up to one the ordinary comparison propagates by the determinant and full support. -/
theorem ordinary_step_at_most_one {T : Word} (hO : OrdinaryCondition T) {l : ℝ} (hl : l ≤ 1)
    (n : ℕ) (h : profile (some T) (n + 2) ≤ l * profile (some T) (n + 1)) :
    profile (some T) (n + 3) ≤ l * profile (some T) (n + 2) := by
  by_cases hz : profile (some T) (n + 1) = 0
  · have hs := (profile_eq_zero_iff T _).mp hz
    rw [(profile_eq_zero_iff T _).mpr (by omega : T.sum < n + 3),
      (profile_eq_zero_iff T _).mpr (by omega : T.sum < n + 2), mul_zero]
  · have hpos : 0 < profile (some T) (n + 1) :=
      lt_of_le_of_ne (profile_nonneg T _) (Ne.symm hz)
    have h₀ := h.trans (mul_le_of_le_one_left hpos.le hl)
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ ≤ profile (some T) (n + 2) ^ 2 := hO n h₀
      _ ≤ _ := by
        rw [pow_two, ← mul_assoc, mul_comm (profile (some T) (n + 1)) l]
        exact mul_le_mul_of_nonneg_right h (profile_nonneg T _)

theorem smoothedPost_of_ordinary_steps {b l γ : ℝ} {W : Option Word} (hb : 0 ≤ b)
    (hfirst : 0 ≤ filteredCoeff b l γ W 1)
    (hraw : ∀ n : ℕ, profile W (n + 2) ≤ l * profile W (n + 1) →
      profile W (n + 3) ≤ l * profile W (n + 2)) : SmoothedPost b l γ W := by
  have h (n : ℕ) : filteredCoeff b l γ W (n + 2) ≤ 0 →
      profile W (n + 3) ≤ l * profile W (n + 2) := by
    induction n with
    | zero =>
        intro hn
        rw [filteredCoeff_step _ _ _ _ (by decide : 0 < 1)] at hn
        exact hraw 0 (by linarith only [mul_nonneg hb hfirst, hn])
    | succ n ih =>
        intro hn
        by_cases hp : filteredCoeff b l γ W (n + 2) ≤ 0
        · exact hraw (n + 1) (ih hp)
        · rw [filteredCoeff_step _ _ _ _ (by omega : 0 < n + 2)] at hn
          exact hraw (n + 1) (by linarith only [mul_nonneg hb (le_of_not_ge hp), hn])
  intro i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h n

theorem filtered_first_at_lower_rate {M : ℕ} (hM : 3 ≤ M) {b l : ℝ} (hb : b ∈ Icc 0 1)
    (hl : l ≤ pathRate b) {T : Word} (hT : 0 < T.sum) :
    0 ≤ filteredCoeff b l (pathCorrection M b) (some T) 1 := by
  rw [filteredCoeff_one, profile_one hT, profile_zero]
  apply sub_nonneg.mpr
  have hγ := pathCorrection_nonneg (by omega : 2 ≤ M) hb
  have hd : l - b ≤ pathDelta b := sub_le_sub_right hl b
  exact (mul_le_mul_of_nonneg_right hd (by linarith)).trans (pathDelta_correction_le_one hM hb)

/-- The post bound holds for every rate between the fixed pole and the curve rate. -/
theorem fixedPole_smoothedPost {M : ℕ} (hM : 3 ≤ M) {b l : ℝ} (hb : b ∈ Icc 0 1)
    (hbl : b ≤ l) (hl : l ≤ pathRate b) {T : Word} (hO : OrdinaryCondition T)
    (hG : ∀ z ∈ Icc (0 : ℝ) 1, SmoothedOrder z (pathRate z) (pathCorrection M z) (some T)) :
    SmoothedPost b l (pathCorrection M b) (some T) := by
  by_cases hT : T.sum = 0
  · intro i hi _
    rw [(profile_eq_zero_iff T _).mpr (by omega : T.sum < i + 1),
      (profile_eq_zero_iff T _).mpr (by omega : T.sum < i), mul_zero]
  have hTpos := Nat.pos_of_ne_zero hT
  by_cases hl₁ : l ≤ 1
  · exact smoothedPost_of_ordinary_steps hb.1 (filtered_first_at_lower_rate hM hb hl hTpos)
      (ordinary_step_at_most_one hO hl₁)
  · obtain ⟨z, hz, hzrate⟩ := intermediate_value_Icc hb.1 continuous_pathRate.continuousOn
      (show l ∈ Icc (pathRate 0) (pathRate b) by exact ⟨by simpa using le_of_not_ge hl₁, hl⟩)
    have uz : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans hb.2⟩
    have hg := hG z uz
    have hp := path_smoothedPost (by omega : 2 ≤ M) hG uz
    have hfirst := pathCoeff_one_nonneg hM uz hTpos
    change 0 ≤ filteredCoeff z (pathRate z) (pathCorrection M z) (some T) 1 at hfirst
    rw [hzrate] at hg hp hfirst
    intro i hi hn
    apply hp i hi
    by_contra! hpos
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hδ : l - b ≤ 1 := (sub_le_sub_right hl b).trans (pathDelta_bounds hb).2
    have hpay : (l - b) * (pathCorrection M b - pathCorrection M z) ≤
        (b - z) * filteredCoeff z l (pathCorrection M z) (some T) 0 := by
      rw [filteredCoeff_zero, profile_zero]
      exact correction_compensated hM hz.1 hz.2 hb.2 hbl hδ
    refine hn.not_gt (positive_of_changePole hb.1 hz.2 hpay ?_ hpos)
    intro j hj
    obtain rfl | rfl | hj₂ : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
    · rw [filteredCoeff_zero, profile_zero]
      exact add_nonneg zero_le_one (pathCorrection_nonneg (by omega) uz)
    · exact hfirst
    · exact (filteredCoeff_pos_before hg hj₂ (by omega) hpos).le

theorem fixedPole_smoothedOrder {M : ℕ} (hM : 3 ≤ M) {b l : ℝ} (hb : b ∈ Icc 0 1)
    (hbl : b ≤ l) (hl : l ≤ pathRate b) {T : Word} (hO : OrdinaryCondition T)
    (hG : ∀ z ∈ Icc (0 : ℝ) 1, SmoothedOrder z (pathRate z) (pathCorrection M z) (some T)) :
    SmoothedOrder b l (pathCorrection M b) (some T) :=
  smoothedOrder_of_post hb.1 (fixedPole_smoothedPost hM hb hbl hl hO hG)

end Vatter
