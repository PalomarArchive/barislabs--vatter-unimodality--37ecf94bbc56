module

public import Cumulative

/-!
# Exact rank counts and the manuscript's prefix convention

The right-to-left recurrences follow from reversing both words. In the statements,
the column indexed by d is for the positive part d + 1.
-/

@[expose] public section


namespace Vatter

/-- The fitting words of weight exactly n. -/
def wordsOfWeight (X : Word) (n : ℕ) : Finset Word :=
  (words X).filter fun U => U.sum = n

@[simp] theorem mem_wordsOfWeight {X U : Word} {n : ℕ} :
    U ∈ wordsOfWeight X n ↔ Fits U X ∧ U.sum = n := by
  simp [wordsOfWeight, mem_words]

/-- Ordinary ranks count distinct fitting words of exactly the indicated weight. -/
theorem rank_eq_card (X : Word) (n : ℕ) :
    rank (some X) n = (wordsOfWeight X n).card := by
  cases n with
  | zero => simp [rank, cum, columnWords, wordsAtMost, wordsOfWeight]
  | succ n =>
      have hpart : wordsAtMost X (n+1) = wordsAtMost X n ∪ wordsOfWeight X (n+1) := by
        ext U
        simp only [mem_wordsAtMost, Finset.mem_union, mem_wordsOfWeight]
        constructor
        · rintro ⟨hf, hu⟩
          by_cases h : U.sum ≤ n
          · exact Or.inl ⟨hf, h⟩
          · exact Or.inr ⟨hf, by omega⟩
        · rintro (⟨hf, hu⟩ | ⟨hf, hu⟩) <;> exact ⟨hf, by omega⟩
      have hd : Disjoint (wordsAtMost X n) (wordsOfWeight X (n+1)) := by
        rw [Finset.disjoint_left]
        intro U hU hV
        have := (mem_wordsAtMost.mp hU).2
        have := (mem_wordsOfWeight.mp hV).2
        omega
      simp only [rank, cum, columnWords, Option.elim_some, hpart,
        Finset.card_union_of_disjoint hd, Nat.cast_add, add_sub_cancel_left]

theorem cum_reverse (X : Word) (n : ℕ) : cum (some X.reverse) n = cum (some X) n := by
  have hr : (wordsAtMost X n).image List.reverse = wordsAtMost X.reverse n := by
    ext U
    rw [Finset.mem_image, mem_wordsAtMost]
    constructor
    · rintro ⟨V, hV, rfl⟩
      obtain ⟨hf, hw⟩ := mem_wordsAtMost.mp hV
      exact ⟨hf.reverse, by simpa using hw⟩
    · rintro ⟨hU, hw⟩
      exact ⟨U.reverse, mem_wordsAtMost.mpr ⟨by simpa using hU.reverse, by simpa using hw⟩,
        List.reverse_reverse U⟩
  change ((wordsAtMost X.reverse n).card : ℚ) = (wordsAtMost X n).card
  rw [← hr, Finset.card_image_of_injective _ List.reverse_injective]

theorem rank_reverse (X : Word) (n : ℕ) : rank (some X.reverse) n = rank (some X) n := by
  cases n <;> simp [rank, cum_reverse]

theorem ratio_reverse (X : Word) (n : ℕ) : ratio X.reverse n = ratio X n := by
  simp [ratio, cum_reverse]

/-- The prefix before the last eligible position, absent if none is eligible. -/
def lastPrefix (d : ℕ) (X : Word) : Option Word :=
  (column d X.reverse).map List.reverse

/-- A present last prefix ends immediately before the last eligible position. -/
theorem lastPrefix_eq_some_iff (d : ℕ) (X Y : Word) :
    lastPrefix d X = some Y ↔
      ∃ (a : ℕ) (S : Word), X = Y ++ a :: S ∧ d < a ∧ ∀ b ∈ S, b ≤ d := by
  have h : lastPrefix d X = some Y ↔ column d X.reverse = some Y.reverse := by
    cases hc : column d X.reverse with
    | none => simp [lastPrefix, hc]
    | some V =>
        simp only [lastPrefix, hc, Option.map_some, Option.some.injEq]
        constructor <;> intro he
        · simpa using congrArg List.reverse he
        · simpa using congrArg List.reverse he
  rw [h, column_eq_some_iff]
  constructor
  · rintro ⟨P, a, he, hp, ha⟩
    have he' : X = Y ++ a :: P.reverse := by
      simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse he
    exact ⟨a, P.reverse, he', ha, by simpa using hp⟩
  · rintro ⟨a, S, he, ha, hs⟩
    have he' : X.reverse = S.reverse ++ a :: Y.reverse := by
      simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse he
    exact ⟨S.reverse, a, he', by simpa using hs, ha⟩

private theorem rank_option_reverse (X : Option Word) (n : ℕ) :
    rank (X.map List.reverse) n = rank X n := by
  cases X <;> simp [rank_reverse]

/-- Delete the final part and use its last eligible position. -/
theorem rank_last_recurrence (X : Word) (n : ℕ) :
    rank (some X) (n+1) = ∑ j ∈ Finset.range (n+1), rank (lastPrefix (n-j) X) j := by
  simpa [rank_reverse, lastPrefix, rank_option_reverse] using rank_recurrence X.reverse n

theorem rank_cons_sub (a : ℕ) (X : Word) (n : ℕ) :
    rank (some (a :: X)) (n+1) - rank (some X) (n+1) =
      ∑ j ∈ Finset.range (n+1), if n-j < a then
        rank (some X) j - rank (column (n-j) X) j else 0 := by
  rw [rank_recurrence, rank_recurrence X, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : n-j < a <;> simp [column, h]

/-- Appending a capacity adds the differences of the corresponding prefix ranks. -/
theorem rank_snoc_sub (a : ℕ) (X : Word) (n : ℕ) :
    rank (some (X ++ [a])) (n+1) - rank (some X) (n+1) =
      ∑ j ∈ Finset.range (n+1), if n-j < a then
        rank (some X) j - rank (lastPrefix (n-j) X) j else 0 := by
  have hrev : (X ++ [a]).reverse = a :: X.reverse := by simp
  simpa only [← hrev, rank_reverse, lastPrefix, rank_option_reverse] using
    rank_cons_sub a X.reverse n

theorem ratio_prefix {X Y : Word} (h : X <+: Y) (n : ℕ) : ratio X n ≤ ratio Y n := by
  simpa [ratio_reverse] using (ratio_comparison Y.reverse).2 X.reverse h.reverse n

theorem ratio_mem_Icc (X : Word) (n : ℕ) : ratio X n ∈ Set.Icc (1 : ℚ) 2 := by
  constructor
  · apply (le_div_iff₀ (cum_pos X n)).mpr
    simpa using (cum_rank_mono (some X) (Nat.le_succ n))
  · apply ((ratio_comparison X).1 (Nat.zero_le n)).trans
    rw [ratio, cum_zero, div_one, cum_recurrence]
    have hc : cum (column 0 X) 0 ≤ 1 := by cases column 0 X <;> simp
    simp only [zero_add, Finset.sum_range_one]
    linarith

theorem rank_le_ratio_mul (X : Word) (n : ℕ) :
    rank (some X) (n+2) ≤ ratio X (n+1) * rank (some X) (n+1) := by
  have h : ratio X (n+1) * cum (some X) n ≤ cum (some X) (n+1) :=
    (le_div_iff₀ (cum_pos X n)).mp ((ratio_comparison X).1 (Nat.le_succ n))
  simp only [rank, mul_sub, ratio_mul_cum]
  linarith

/-- Lemma 2.1, with rank one corresponding to index zero in the ratios. -/
theorem cumulative_comparison (X : Word) :
    Antitone (ratio X) ∧
      (∀ Y, Y <+: X → ∀ n, ratio Y n ≤ ratio X n) ∧
      (∀ n, ratio X n ∈ Set.Icc (1 : ℚ) 2) ∧
      (∀ n, rank (some X) (n+2) ≤ ratio X (n+1) * rank (some X) (n+1)) :=
  ⟨(ratio_comparison X).1, fun _ h => ratio_prefix h,
    ratio_mem_Icc X, rank_le_ratio_mul X⟩

end Vatter
