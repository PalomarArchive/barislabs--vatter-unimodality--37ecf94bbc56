module

public import ConstantProfiles
public import FailureReduction

/-! Every ordering of a failed maximum split has two nonconstant arms. -/

@[expose] public section

namespace Vatter

open Set

/-- Every ordinary ratio or window ratio of a constant profile is at most one. -/
theorem ConstantProfile.witnessRate_le_one {Y : Word} (h : ConstantProfile Y)
    {M j : ℕ} (hj : M < j) : witnessRate M Y j ≤ 1 := by
  have ha (a c : ℕ) (hac : a ≤ c) : profile (some Y) c ≤ profile (some Y) a := by
    rw [h c, h a]
    split_ifs <;> norm_num
    omega
  apply (witnessRate_le_iff_mul hj zero_le_one).mpr
  simp only [one_mul]
  exact ⟨fun i _ => ha _ _ (by omega), fun d _ _ =>
    Finset.sum_le_sum fun s _ => ha _ _ (by omega)⟩

/-- An established ordinary condition rules out any ordinary failure. -/
theorem OrdinaryFailure.false_of_ordinary {X : Word} {k : ℕ} (hF : OrdinaryFailure X k)
    (hO : OrdinaryCondition X) : False := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hF.rank_ge_two
  exact hF.determinant.not_ge (hO n hF.nonincrease)

/-- A failed maximum split admits neither a leading absent arm nor a trailing absent arm. -/
theorem SplitFailure.arms_ne_nil {M k : ℕ} {b : ℝ} {X H Y : Word}
    (hF : SplitFailure M b (H ++ M :: Y) k) (hM : 3 ≤ M) (hb : b ∈ Icc 0 1)
    (hL : LighterHypotheses X) (hH : Bounded M H) (hY : Bounded M Y)
    (hHp : PositiveHost H) (hYp : PositiveHost Y) (hw : (H ++ M :: Y).sum ≤ X.sum) :
    H ≠ [] ∧ Y ≠ [] := by
  -- The two ends give the same rank series, including the singleton case.
  have atEnd {K : Word} (hK : Bounded M K) (hp : PositiveHost K) (hwt : K.sum < X.sum)
      (hf : SplitFailure M b (K ++ [M]) k) : False := by
    by_cases hn : K = []
    · subst K
      have h := constantProfile_singleton M
      have ht : 1 ≤ pathRate b := by
        simpa only [pathRate_zero] using pathRate_mono (u := 0) le_rfl hb.1
      cases hf with
      | geometric hk hneg hpos => exact hpos.not_ge (h.smoothedOrder hb.1 ht k hk hneg)
      | ordinary _ hF => exact hF.false_of_ordinary h.ordinary
    cases hf with
    | geometric hk hneg hpos =>
      exact hpos.not_ge (no_geometric_failure_end hM hK (hp.sum_pos hn) hb
        (hL.geometric K hp hwt M hM hK b hb) k hk hneg)
    | ordinary _ h => exact no_ordinary_failure_end hM hK (hp.sum_pos hn) (hL.ordinary K hp hwt) h
  simp only [List.sum_append, List.sum_cons] at hw
  constructor
  · rintro rfl
    exact atEnd hY hYp (by omega) (hF.transport (hostSeries_max_swap hH hY))
  · rintro rfl
    exact atEnd hH hHp (by omega) hF

/-- Package both high rectangles and exclude constant profiles by their witness bound. -/
theorem SplitFailure.nonconstant_orders {M k : ℕ} {b : ℝ} {X H Y : Word}
    (hF : SplitFailure M b (H ++ M :: Y) k) (hM : 3 ≤ M) (hb : b ∈ Icc 0 1)
    (hL : LighterHypotheses X) (hH : Bounded M H) (hY : Bounded M Y)
    (hHp : PositiveHost H) (hYp : PositiveHost Y) (hw : (H ++ M :: Y).sum ≤ X.sum) :
    HighRectangle M b H Y k ∧ HighRectangle M b Y H k ∧
      ¬ ConstantProfile H ∧ ¬ ConstantProfile Y := by
  obtain ⟨hnH, hnY⟩ := hF.arms_ne_nil hM hb hL hH hY hHp hYp hw
  have hw' : (Y ++ M :: H).sum ≤ X.sum := by simp at hw ⊢; omega
  have hR := hF.high_rectangle hM hb hL hH hY hHp hYp hnH hnY hw
  have hR' := hF.high_rectangle_of_series_eq (hostSeries_max_swap hH hY) hM hb hL hY hH
    hYp hHp hnY hnH hw'
  have ht : 1 ≤ pathRate b := by
    simpa only [pathRate_zero] using pathRate_mono (u := 0) le_rfl hb.1
  exact ⟨hR, hR', fun h => (ht.trans_lt hR'.high).not_ge (h.witnessRate_le_one hR'.left_room),
    fun h => (ht.trans_lt hR.high).not_ge (h.witnessRate_le_one hR.left_room)⟩

end Vatter
