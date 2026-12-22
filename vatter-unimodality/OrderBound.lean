module

public import FailureReduction
public import PairInterface

/-! One-order estimates for the single and paired cases of Section 5. -/

@[expose] public section

namespace Vatter

open PowerSeries Set
noncomputable section

/-- Past the cut, the ordinary negative tail at a higher rate pays the path charge. -/
theorem pathCharge_le_neg_tiltedRank {M j : ℕ} (hM : 3 ≤ M) {b l : ℝ}
    (hb : b ∈ Icc 0 1) {Y : Word} (hY₁ : 0 < Y.sum) (hl : pathRate b ≤ l)
    (hj : pathCut M b Y < j) : pathCharge M b Y j ≤ -tiltedRank l Y j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [tiltedRank_of_pos l Y (Nat.succ_pos i), Nat.succ_sub_one, neg_sub]
  apply le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_right hl (profile_nonneg Y i)) _)
  obtain hlt | heq := lt_or_eq_of_le (show pathCut M b Y ≤ i by omega)
  · rw [pathCharge_after hlt]
  subst i
  have hq := one_le_pathCut M b Y
  have ha : 0 ≤ pathCoeff M b (some Y) (pathCut M b Y) := by
    by_cases h : 2 ≤ pathCut M b Y
    · exact (pathCoeff_pos_at_cut h).le
    · rw [show pathCut M b Y = 1 by omega]
      exact pathCoeff_one_nonneg hM hb hY₁
  rw [pathCharge_first, pathCoeff, filteredCoeff_step _ _ _ _ (by omega)]
  exact (neg_le_neg (le_add_of_nonneg_left (mul_nonneg hb.1 ha))).trans_eq (by ring)

/-- A bound and sign data for the left arm of an ordered split. -/
structure LeftArmSigns (M : ℕ) (b : ℝ) (H : Word) : Prop where
  order : SmoothedOrder b (pathRate b) (pathCorrection M b) (some H)
  charge : ∀ i, 0 ≤ pathCharge M b H i
  gain : ∀ i ≤ pathCut M b H, 0 ≤ pathGainCoeff M b H i

/-- The shared left-arm signs use the lighter hypotheses only on smaller hosts. -/
theorem leftArmSigns_of_lighter {M : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {X H Y : Word} (hL : LighterHypotheses X) (hH : Bounded M H)
    (hHp : PositiveHost H) (hHn : H ≠ []) (hw : (H ++ M :: Y).sum ≤ X.sum) :
    LeftArmSigns M b H := by
  have hwH : H.sum < X.sum := by simp at hw; omega
  have hwHM : (H ++ [M]).sum ≤ X.sum := by simp at hw ⊢; omega
  have hG := hL.geometric H hHp hwH M hM hH
  exact ⟨hG b hb, pathCharge_nonneg hM hb (path_smoothedPost (by omega) hG hb),
    fun _ hi => pathGainCoeff_nonneg_through_cut hM hb hL hHp hHn hH hwHM hi⟩

/-- The single-order gain signs rule out this positive test. -/
theorem single_order_contradiction {M k : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y) (hH₁ : 0 < H.sum)
    (hL : LeftArmSigns M b H) (hR : HighRectangle M b H Y k)
    (hSigns : SingleGainSigns M b (witnessRate M Y (k - pathCut M b H)) Y
      (k - pathCut M b H)) : False := by
  let p := pathCut M b H
  let v := k - p
  have hv : M < v := hR.left_room
  have hk : p + v = k := by dsimp only [v]; omega
  have h := path_rectangle_upper hM hv hb hH hY hH₁ hL.order hL.gain hR.rate_eq.le
  dsimp only at h
  change _ ≤ -(∑ j ∈ Finset.range (v + 1), pathCharge M b H (p + v + 1 - j) *
    appliedGainCoeff M b (witnessRate M Y v) Y j) at h
  rw [hk] at h
  apply hR.tilted_pos.not_ge (h.trans (neg_nonpos.mpr (Finset.sum_nonneg ?_)))
  intro j hj
  exact mul_nonneg (hL.charge _) (hSigns _ (by have := Finset.mem_range.mp hj; omega))

/-- Reindex the second outer sum by the degree of its left-arm gain. -/
theorem sum_Ioc_reverse_range (a n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Ioc a n, f (n - j) = ∑ i ∈ Finset.range (n - a), f i := by
  refine Finset.sum_bij' (fun j _ => n - j) (fun i _ => n - i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    <;> simp only [Finset.mem_Ioc, Finset.mem_range] <;> omega

/-- In one paired order, keep the second tail where it can pay the opposite first sum. -/
theorem ordered_sum_neg {M k : ℕ} (hM : 3 ≤ M) {b : ℝ} (hb : b ∈ Icc 0 1)
    {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y)
    (hH₁ : 0 < H.sum) (hY₁ : 0 < Y.sum) (hL : LeftArmSigns M b H)
    (hR : HighRectangle M b H Y k) :
    let p := pathCut M b H
    let q := pathCut M b Y
    let v := k - p
    let v' := k - q
    let n := k + 1
    (∑ j ∈ Finset.range (v + 1), pathCharge M b H (n - j) *
        appliedGainCoeff M b (witnessRate M Y v) Y j) +
      (∑ i ∈ Finset.range (min v' p + 1),
        pathCharge M b Y (n - i) * pathGainCoeff M b H i) < 0 := by
  let p := pathCut M b H
  let q := pathCut M b Y
  let v := k - p
  let v' := k - q
  let n := k + 1
  have hv : M < v := hR.left_room
  have hv' : M < v' := hR.right_room
  have hk : p + v = k := by dsimp only [v]; omega
  have hcard : n - max v q = min v' p + 1 := by
    dsimp only [n, v']
    omega
  have h := path_rectangle_upper_keep hM hv hb hH hY hH₁ hL.order hL.gain hR.rate_eq.le q
  dsimp only at h
  change _ ≤ -(∑ j ∈ Finset.range (v + 1), pathCharge M b H (p + v + 1 - j) *
        appliedGainCoeff M b (witnessRate M Y v) Y j) +
      ∑ j ∈ Finset.Ioc (max v q) (p + v + 1),
        tiltedRank (witnessRate M Y v) Y j * pathGainCoeff M b H (p + v + 1 - j) at h
  rw [hk] at h
  have hdom : (∑ j ∈ Finset.Ioc (max v q) n,
      tiltedRank (witnessRate M Y v) Y j * pathGainCoeff M b H (n - j)) ≤
      -(∑ j ∈ Finset.Ioc (max v q) n, pathCharge M b Y j * pathGainCoeff M b H (n - j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hj₁, _⟩ := Finset.mem_Ioc.mp hj
    rw [← neg_mul]
    have hpay := pathCharge_le_neg_tiltedRank hM hb hY₁ hR.high.le
      (show pathCut M b Y < j by omega)
    exact mul_le_mul_of_nonneg_right (le_neg.mp hpay) (hL.gain _ (by dsimp only [n]; omega))
  have hn := hR.tilted_pos.trans_le (h.trans (add_le_add le_rfl hdom))
  rw [← neg_add, neg_pos] at hn
  have hr := sum_Ioc_reverse_range (max v q) n
    (fun i => pathCharge M b Y (n - i) * pathGainCoeff M b H i)
  rw [hcard] at hr
  refine lt_of_eq_of_lt (congrArg (_ + ·) (hr.symm.trans ?_)) hn
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.sub_sub_self (Finset.mem_Ioc.mp hj).2]

end

end Vatter
