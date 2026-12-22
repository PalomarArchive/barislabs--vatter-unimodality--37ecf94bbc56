module

public import FallVectors
public import Mathlib.Tactic.IntervalCases

/-!
# Local sign tests for the table

All finite tests here are over integer vectors with explicit zero padding.
Long repeated blocks reduce to four repetitions.
-/

@[expose] public section


namespace Vatter

open PowerSeries

private theorem vectorEntry_nonneg (v : List ℤ) (hv : ∀ x ∈ v, 0 ≤ x) (j : ℕ) :
    0 ≤ vectorEntry v j := by
  induction v generalizing j with
  | nil => simp
  | cons b v ih =>
      cases j with
      | zero => exact hv b List.mem_cons_self
      | succ j => exact ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) j

/-- A finite vector with at most one negative coefficient, at the end of the prefix. -/
theorem vector_nonneg_except (p s : List ℤ) (a : ℤ)
    (hp : ∀ x ∈ p, 0 ≤ x) (hs : ∀ x ∈ s, 0 ≤ x) (i : ℕ)
    (hi : i ≠ p.length) : 0 ≤ vectorEntry (p++a::s) i := by
  by_cases hj : i < p.length
  · rw [vectorEntry_append_left p _ hj]
    exact vectorEntry_nonneg p hp i
  · rw [vectorEntry_append_right p _ (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, i-p.length = j+1 := ⟨i-p.length-1, by omega⟩
    rw [hj, vectorEntry_cons_succ]
    exact vectorEntry_nonneg s hs j

theorem vector_neg_at (p s : List ℤ) (a : ℤ) (ha : a < 0) :
    vectorEntry (p++a::s) p.length < 0 := by
  rw [vectorEntry_append_right p _ le_rfl, Nat.sub_self, vectorEntry_cons_zero]
  exact ha

theorem vector_nonnegative (v : List ℤ) (hv : ∀ x ∈ v, 0 ≤ x) :
    FallNonneg (vectorSeries v) := by
  intro i
  rw [coeff_vectorSeries]
  exact_mod_cast vectorEntry_nonneg v hv i

theorem FallRow.tests (row : FallRow) (n : ℕ) :
    VectorTests (vectorWindow row.filtered n) n 0 True := by
  cases row
  case oneLarge k =>
    apply vectorTests_repeat [2,0,3,3,2] [-1,1,1] 3 (lo := 0) (by decide)
      (k := k) ?_ (by omega)
    intro j hj hj4 q
    interval_cases j
    all_goals
      apply vectorTests_of_finite _ (fun _ => 0) _ (by simp)
      decide
  all_goals
    apply vectorTests_of_finite _ (fun _ => 0) _ (by simp)
    decide

theorem constant_vector_tests (k n : ℕ) :
    VectorTests (vectorWindow ([2,0] ++ List.replicate k 1 ++ [-1,1]) n) n
      (if k = 1 ∧ n = 4 then 1 else 0) (1 ≤ k) := by
  by_cases hk : 2 ≤ k
  · have h : k ≠ 1 := by omega
    simp only [h, false_and, ite_false]
    have ht := vectorTests_repeat [2,0] [-1,1] 1 (lo := 2) (by decide)
      (k := k) ?_ hk n
    · unfold VectorTests at ht ⊢
      exact ⟨ht.1, fun _ => ht.2.1 trivial, ht.2.2⟩
    · intro j hj hj4 q
      interval_cases j
      all_goals
        apply vectorTests_of_finite _ (fun _ => 0) _ (by simp)
        decide
  · interval_cases k
    all_goals
      apply vectorTests_of_finite _ _ _ (by intro q; split_ifs <;> norm_num)
      decide

theorem FallRow.weight (row : FallRow) :
    (gapHost row.gaps).sum =
      match row with
      | .zeroOne => 3
      | .oneOne => 4
      | .oneLarge k => k+5
      | .zeroZeroOne => 5
      | .zeroOneOne => 6
      | .oneOneOne => 7
      | .zeroOneOneOne => 9
      | .oneOneOneOne => 10 := by
  cases row <;> simp [FallRow.gaps, gapHost, unitHost]
  omega

def FallRow.loss (row : FallRow) : ℕ := (gapHost row.gaps).sum + 1 - row.offset

theorem FallRow.loss_bound (row : FallRow) :
    2 ≤ row.loss ∧ (gapHost row.gaps).sum ≤ row.loss+1 := by
  cases row <;> simp [FallRow.loss, FallRow.weight, FallRow.offset]

theorem FallRow.vector_losing (row : FallRow) (i : ℕ) :
    vectorEntry row.filtered i < 0 ↔ i = row.loss := by
  have check (v : List ℤ) (loss : ℕ) (hs : loss < v.length)
      (ht : ∀ n : Fin v.length, vectorEntry v n < 0 ↔ n.val = loss) :
      vectorEntry v i < 0 ↔ i = loss := by
    by_cases hi : i < v.length
    · exact ht ⟨i, hi⟩
    · rw [vectorEntry_zero_after v (by omega)]
      omega
  cases row
  case oneLarge k =>
    let p : List ℤ := [2,0,3,3,2] ++ List.replicate k 3
    have hp : ∀ x ∈ p, 0 ≤ x := by
      intro x hx
      simp [p] at hx
      omega
    change vectorEntry (p ++ [-1,1,1]) i < 0 ↔ i = FallRow.loss (.oneLarge k)
    rw [show FallRow.loss (.oneLarge k) = p.length by
      simp [FallRow.loss, FallRow.weight, FallRow.offset, p]]
    exact ⟨fun h => Classical.byContradiction fun hi =>
      (vector_nonneg_except p [1,1] (-1) hp (by decide) i hi).not_gt h,
      fun he => he.symm ▸ vector_neg_at p [1,1] (-1) (by decide)⟩
  all_goals exact check _ _ (by decide) (by decide)

theorem FallRow.rank_losing (row : FallRow) (i : ℕ) :
    coeff i (fallSeries (gapHost row.gaps)) < 0 ↔ i = row.loss := by
  rw [row.filtered_eq, coeff_vectorSeries, Int.cast_lt_zero, row.vector_losing]

end Vatter
