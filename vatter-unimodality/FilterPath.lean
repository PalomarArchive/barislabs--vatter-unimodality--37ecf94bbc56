module

public import GeometricFilter
public import Mathlib.Topology.Order.IntermediateValue

/-! Bounds and continuity on the manuscript's parameter path. -/

@[expose] public section


namespace Vatter

open Set VatterSigns

noncomputable section

theorem bracket_eq_sum (b : ℝ) (M : ℕ) : bracket b M = ∑ n ∈ Finset.range M, b ^ n := by
  induction M with
  | zero => simp [bracket, prefixSum]
  | succ M ih => rw [bracket, prefixSum, ← bracket, ih, Finset.sum_range_succ]

theorem bracket_succ (b : ℝ) (M : ℕ) : bracket b (M + 1) = bracket b M + b ^ M := rfl

theorem one_le_bracket {b : ℝ} (hb : 0 ≤ b) {M : ℕ} (hM : 0 < M) :
    1 ≤ bracket b M := by
  rw [bracket_eq_sum, ← pow_zero b]
  exact Finset.single_le_sum (fun j _ => pow_nonneg hb j) (Finset.mem_range.mpr hM)

theorem path_den_pos {M : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    0 < bracket b M - b ^ M := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [show 2 + n = (n + 1) + 1 by omega, bracket_succ]
  have hS := one_le_bracket hb.1 (Nat.succ_pos n)
  have hp : b ^ (n + 1 + 1) ≤ b ^ (n + 1) := pow_le_pow_of_le_one hb.1 hb.2 (Nat.le_succ _)
  linarith

theorem pathCorrection_nonneg {M : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ pathCorrection M b := div_nonneg (pow_nonneg hb.1 _) (path_den_pos hM hb).le

theorem pathCorrection_mul_bracket {M : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    pathCorrection M b * bracket b M = (1 + pathCorrection M b) * b ^ M := by
  have h := div_mul_cancel₀ (b ^ M) (path_den_pos hM hb).ne'
  change pathCorrection M b * (bracket b M - b ^ M) = b ^ M at h
  linarith

theorem pathCorrection_succ_le {M : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    pathCorrection (M + 1) b ≤ pathCorrection M b := by
  have hp := pow_le_pow_of_le_one hb.1 hb.2 (Nat.le_succ M)
  unfold pathCorrection
  refine div_le_div₀ (pow_nonneg hb.1 _) hp (path_den_pos hM hb) ?_
  rw [bracket_succ]
  exact sub_le_sub (le_add_of_nonneg_right (pow_nonneg hb.1 M)) hp

/-- Raising the ceiling can only lower the correction at a fixed pole. -/
theorem pathCorrection_antitone {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) : pathCorrection N b ≤ pathCorrection M b := by
  induction hMN with
  | refl => rfl
  | @step N hMN ih => exact (pathCorrection_succ_le (hM.trans hMN) hb).trans ih

theorem pathRate_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : pathRate u ≤ pathRate v := by
  unfold pathRate path
  have hv := hu.trans huv
  gcongr

theorem pathDelta_bounds {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    (13 : ℝ) / 20 ≤ pathDelta b ∧ pathDelta b ≤ 1 := by
  have h0 := hb.1
  have h1 := hb.2
  have h := mul_nonneg (sub_nonneg.mpr h1) (show (0 : ℝ) ≤ 21 - 19*b by linarith)
  have h' := mul_nonneg h0 (show (0 : ℝ) ≤ 40 - 19*b by linarith)
  unfold pathDelta pathRate path
  constructor <;> nlinarith only [h, h']

theorem path_le_linear {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    path b ≤ (13 : ℝ) / 20 * b := by
  have h := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
  unfold path
  nlinarith only [h]

private theorem power_le_bracket_fraction {M : ℕ} (hM : 0 < M) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) : (M : ℝ) * b ^ M ≤ b * bracket b M := by
  have h : (∑ _j ∈ Finset.range M, b ^ (M - 1)) ≤ bracket b M := by
    rw [bracket_eq_sum]
    exact Finset.sum_le_sum fun j hj =>
      pow_le_pow_of_le_one hb.1 hb.2 (by have := Finset.mem_range.mp hj; omega)
  simp at h
  have h' := mul_le_mul_of_nonneg_left h hb.1
  rw [show b ^ M = b ^ (M - 1) * b by rw [← pow_succ]; congr 1; omega]
  linarith only [h']

/-- The rank-one loss on the parameter path is at most one. -/
theorem pathDelta_correction_le_one {M : ℕ} (hM : 3 ≤ M) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) : pathDelta b * (1 + pathCorrection M b) ≤ 1 := by
  have hden := path_den_pos (by omega : 2 ≤ M) hb
  have h3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have h := mul_le_mul_of_nonneg_right h3 (pow_nonneg hb.1 M)
  have h' := power_le_bracket_fraction (by omega : 0 < M) hb
  have hS : 0 ≤ bracket b M := (by norm_num : (0 : ℝ) ≤ 1).trans
    (one_le_bracket hb.1 (by omega))
  have hline := path_le_linear hb
  have hδ : pathDelta b ≤ 1 - b / 3 := by unfold pathDelta pathRate; linarith [hb.1]
  have hcost := mul_le_mul_of_nonneg_right hδ hS
  have heq : 1 + pathCorrection M b = bracket b M / (bracket b M - b ^ M) := by
    unfold pathCorrection
    field_simp; ring
  rw [heq, ← mul_div_assoc, div_le_iff₀ hden, one_mul]
  linarith only [h, h', hcost]

@[simp] theorem pathRate_zero : pathRate 0 = 1 := by norm_num [pathRate, path]

theorem pathCorrection_zero {M : ℕ} (hM : 0 < M) : pathCorrection M 0 = 0 := by
  simp [pathCorrection, zero_pow hM.ne']

/-- Any host with positive total capacity has a nonnegative test at one. -/
theorem pathCoeff_one_nonneg {M : ℕ} (hM : 3 ≤ M) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) {W : Word} (hW : 0 < W.sum) :
    0 ≤ pathCoeff M b (some W) 1 := by
  unfold pathCoeff
  rw [filteredCoeff_one, profile_one hW, profile_zero]
  exact sub_nonneg.mpr (pathDelta_correction_le_one hM hb)

/-- A host realising both words of weight two has a positive second test. -/
theorem pathCoeff_two_lower {M : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    {W : Word} (hW : 0 < W.sum) (h2 : profile (some W) 2 = 2) :
    2 - pathRate b ≤ pathCoeff M b (some W) 2 := by
  unfold pathCoeff
  rw [filteredCoeff_step _ _ _ _ (by decide : 0 < 1), h2, profile_one hW, mul_one]
  exact le_add_of_nonneg_left (mul_nonneg hb.1 (pathCoeff_one_nonneg hM hb hW))

theorem continuous_pathRate : Continuous pathRate := by
  unfold pathRate path
  exact continuous_const.add (continuous_id.mul
    (continuous_const.add (continuous_const.mul continuous_id)))

theorem continuous_bracket (M : ℕ) : Continuous fun b : ℝ => bracket b M := by
  simp only [bracket_eq_sum]
  exact continuous_finsetSum (Finset.range M) fun n _ => continuous_id.pow n

theorem continuousOn_pathCorrection {M : ℕ} (hM : 2 ≤ M) :
    ContinuousOn (pathCorrection M) (Icc 0 1) := by
  unfold pathCorrection
  exact (continuous_id.pow M).continuousOn.div
    ((continuous_bracket M).sub (continuous_id.pow M)).continuousOn
    (fun b hb => (path_den_pos hM hb).ne')

theorem continuousOn_pathCoeff {M : ℕ} (hM : 2 ≤ M) (W : Option Word) (i : ℕ) :
    ContinuousOn (fun b => pathCoeff M b W i) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_filteredCoeff continuous_subtype_val
    (continuous_pathRate.comp continuous_subtype_val)
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_pathCorrection hM)) W i

end

end Vatter
