module

public import HighGrowth
public import AppliedGain

/-! The degree-six cap on the cumulative ratio at ceiling three. -/

@[expose] public section


namespace VatterTernary

open Vatter VatterSigns

noncomputable section

private def ternaryCount : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | k + 3 => ternaryCount k + ternaryCount (k+1) + ternaryCount (k+2)

/-- Appending a three realises exactly the three possible positive final parts. -/
private theorem replicate_last {Y : Word} (hY : Bounded 3 Y) (d m : ℕ) :
    lastPrefix d (Y ++ List.replicate (m+1) 3) =
      if d < 3 then some (Y ++ List.replicate m 3) else none := by
  split_ifs with hd
  · rw [List.replicate_succ', ← List.append_assoc, lastPrefix_snoc_of_lt _ hd]
  · apply (lastPrefix_none_iff _ _).mpr
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact (hY a h).trans (by omega)
    · rw [List.eq_of_mem_replicate h]
      omega

private theorem count_recurrence (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), if n-i < 3 then ternaryCount i else 0) =
      ternaryCount (n+1) := by
  rcases n with _ | _ | n
  · norm_num [Finset.sum_range_succ, ternaryCount]
  · norm_num [Finset.sum_range_succ, ternaryCount]
  · change (∑ i ∈ Finset.range (n+3), if n+2-i < 3 then ternaryCount i else 0) = _
    rw [Finset.sum_range_add]
    have hzero : (∑ i ∈ Finset.range n, if n+2-i < 3 then ternaryCount i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact ite_eq_right (by have := Finset.mem_range.mp hi; omega)
    rw [hzero, zero_add]
    norm_num [Finset.sum_range_succ, show n+2-(n+1) = 1 by omega,
      show n+2-n = 2 by omega]
    rfl

private theorem replicate_profile {Y : Word} (hY : Bounded 3 Y) {n m : ℕ} (h : n ≤ m) :
    profile (some (Y ++ List.replicate m 3)) n = ternaryCount n := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
      cases n with
      | zero => simp [ternaryCount]
      | succ n =>
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          have hr : profile (some (Y ++ List.replicate (m+1) 3)) (n+1) =
              ∑ i ∈ Finset.range (n+1),
                profile (lastPrefix (n-i) (Y ++ List.replicate (m+1) 3)) i := by
            simpa only [profile, Rat.cast_sum] using
              congrArg (fun q : ℚ => (q : ℝ))
                (rank_last_recurrence (Y ++ List.replicate (m+1) 3) n)
          rw [hr, ← count_recurrence n]
          apply Finset.sum_congr rfl
          intro i hi
          have his := Finset.mem_range.mp hi
          rw [replicate_last hY]
          split_ifs with ht
          · exact ih i his (by omega)
          · exact profile_none _

private theorem ternary_cum_small {Y : Word} (hY : Bounded 3 Y) :
    realCum (Y ++ List.replicate 6 3) 5 = 28 ∧
    realCum (Y ++ List.replicate 6 3) 6 = 52 := by
  have hsum (n : ℕ) (hn : n ≤ 6) : realCum (Y ++ List.replicate 6 3) n =
      ∑ r ∈ Finset.range (n+1), ternaryCount r := by
    rw [← sum_profile]
    apply Finset.sum_congr rfl
    intro i hi
    exact replicate_profile hY (by have := Finset.mem_range.mp hi; omega)
  rw [hsum 5 (by omega), hsum 6 (by omega)]
  norm_num [Finset.sum_range_succ, ternaryCount]

/-- A ternary host at rank at least six has witness rate at most 13/7. -/
theorem ternary_witness_cap {j : ℕ} {Y : Word} (hY : Bounded 3 Y) (hj : 6 ≤ j) :
    witnessRate 3 Y j ≤ 13 / 7 := by
  let T := Y ++ List.replicate 6 3
  have hratio : realRatio T 5 = 13 / 7 := by
    have h := realRatio_mul T 5
    obtain ⟨h5, h6⟩ := ternary_cum_small hY
    dsimp only [T] at h
    rw [h5, h6] at h
    linarith only [h]
  calc
    _ ≤ realRatio Y (j - 1) := witnessRate_le_cumulativeRatio (by omega) (by omega) Y
    _ ≤ realRatio Y 5 := realRatio_anti Y (by omega)
    _ ≤ realRatio T 5 := realRatio_prefix ⟨_, rfl⟩ 5
    _ = _ := hratio

/-- The Section 8.2 paired rate, with the ternary weight one quarter. -/
def ternaryPairedRate (b l : ℝ) : ℝ := (3 * pathRate b + l) / 4

theorem ternary_paired_lt_three_halves {j : ℕ} {b : ℝ} {Y : Word}
    (hY : Bounded 3 Y) (hj : 6 ≤ j) (hb : b ∈ Set.Icc (0 : ℝ) (2 / 3)) :
    ternaryPairedRate b (witnessRate 3 Y j) < 3 / 2 := by
  have hpath : pathRate b ≤ 184 / 135 := (pathRate_mono hb.1 hb.2).trans
    (by norm_num [pathRate, path])
  have h := ternary_witness_cap hY hj
  unfold ternaryPairedRate
  linarith only [hpath, h]

end

end VatterTernary

#print axioms VatterTernary.ternary_witness_cap
#print axioms VatterTernary.ternary_paired_lt_three_halves

