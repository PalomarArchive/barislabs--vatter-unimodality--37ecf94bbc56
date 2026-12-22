module

public import Fall

/-!
# Ordinary counts at every exceptional rank

These are the four consecutive counts in Appendix B, with the additional
earlier count for the fourth row.
-/

@[expose] public section


namespace Vatter

/-- The four ordinary counts beginning one rank before the exception. -/
def FallRow.four : FallRow → ℝ × ℝ × ℝ × ℝ
  | .zeroOne => (1,2,1,0)
  | .oneOne => (2,3,1,0)
  | .oneLarge _ | .zeroZeroOne => (3,3,1,0)
  | .zeroOneOne => (5,4,1,0)
  | .oneOneOne => (5,8,5,1)
  | .zeroOneOneOne => (13,13,6,1)
  | .oneOneOneOne => (21,18,7,1)

private theorem oneLarge_four (k : ℕ) :
    let f n := (vectorEntry (FallRow.ordinary (.oneLarge k)) n : ℝ)
    (f (k+3), f (k+4), f (k+5), f (k+6)) = (3,3,1,0) := by
  let v := ([1,1,2] : List ℤ) ++ List.replicate (k+2) 3 ++ [1]
  have hpre (j : ℕ) (hj : j < k+2) : vectorEntry v (j+3) = 3 := by
    change vectorEntry (List.replicate (k+2) 3 ++ [1]) j = 3
    rw [vectorEntry_append_left _ _ (by simpa using hj)]
    exact vectorEntry_replicate _ _ hj
  have hend : vectorEntry v (k+5) = 1 := by
    dsimp [v]
    rw [vectorEntry_append_right _ _ (by simp)]
    simp
  have hz : vectorEntry v (k+6) = 0 := vectorEntry_zero_after v (by simp [v])
  change ((vectorEntry v (k+3) : ℝ), (vectorEntry v (k+4) : ℝ),
    (vectorEntry v (k+5) : ℝ), (vectorEntry v (k+6) : ℝ)) = _
  rw [hpre k (by omega), hpre (k+1) (by omega), hend, hz]
  norm_num

theorem HasFallRow.four_counts {X : Word} {r : ℕ} {row : FallRow}
    (h : HasFallRow X r row) :
    (profile (some X) (r-1), profile (some X) r, profile (some X) (r+1),
      profile (some X) (r+2)) = row.four := by
  have hr := h.2
  rw [h.1.weight, FallRow.weight] at hr
  simp only [h.1.profile_eq]
  cases row
  case oneLarge k =>
    have he : r = k+4 := by simp [FallRow.offset] at hr; omega
    subst r
    exact oneLarge_four k
  all_goals
    subst r
    norm_num [FallRow.four, FallRow.offset, FallRow.ordinary, vectorEntry]

theorem HasFallRow.row_four_previous {X : Word} {r : ℕ} (h : HasFallRow X r .zeroOneOne) :
    profile (some X) (r-2) = 3 := by
  have hr := h.2
  rw [h.1.weight, FallRow.weight] at hr
  have he : r = 5 := by simpa [FallRow.offset] using hr
  rw [h.1.profile_eq, he]
  norm_num [FallRow.ordinary, vectorEntry]

theorem HasFallRow.ranks {X : Word} {r : ℕ} {row : FallRow} (h : HasFallRow X r row) :
    2 ≤ r ∧ r < X.sum := by
  have hw := h.1.weight
  rw [FallRow.weight] at hw
  have hr := h.2
  cases row <;> simp only [FallRow.offset] at hr <;> simp at hw <;> omega

theorem HasFallRow.not_constant {X : Word} {r : ℕ} {row : FallRow} (h : HasFallRow X r row) :
    ¬ ConstantProfile X := by
  intro hc
  have hle : profile (some X) r ≤ 1 := by rw [hc r]; split_ifs <;> norm_num
  have he := congrArg (fun t : ℝ × ℝ × ℝ × ℝ => t.2.1) h.four_counts
  cases row <;> norm_num [FallRow.four] at he <;> linarith only [he, hle]

theorem HasFallRow.violates {X : Word} {r : ℕ} {row : FallRow} (h : HasFallRow X r row) :
    ¬ FallInequality X r := by
  rw [fallInequality_iff_coeff (by have := h.ranks.1; omega)]
  apply not_le_of_gt
  apply (h.1.loss _).mpr
  unfold FallRow.loss
  rw [← h.1.weight]
  have he := h.2
  have hr := h.ranks.1
  omega

/-- Falling-rank comparisons at and above the weight use the genuine zero extension. -/
theorem fall_at_or_after_weight {X : Word} {r : ℕ} (hp : PositiveHost X)
    (hc : ¬ ConstantProfile X) (hr : 1 ≤ r) (hw : X.sum ≤ r) : FallInequality X r := by
  apply (fall_iff_not_exception hp hc hr).mpr
  rintro ⟨_, h⟩
  exact not_lt_of_ge hw h.ranks.2

end Vatter
