module

public import Counts
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Cumulative comparison

Prepending a capacity cannot decrease a ratio. A telescoping sum over nested
first-eligible columns shows that the ratios are nonincreasing in the rank.
Reversal in FittingRanks gives the prefix comparison.
-/

@[expose] public section


namespace Vatter

theorem cum_nonneg (X : Option Word) (n : ℕ) : 0 ≤ cum X n := by
  unfold cum
  exact_mod_cast Nat.zero_le (columnWords X n).card

theorem cum_pos (X : Word) (n : ℕ) : 0 < cum (some X) n := by
  have : [] ∈ wordsAtMost X n := mem_wordsAtMost.mpr ⟨.nil X, by simp⟩
  change 0 < ((wordsAtMost X n).card : ℚ)
  exact_mod_cast Finset.card_pos.mpr ⟨[], this⟩

@[simp] theorem cum_none (n : ℕ) : cum none n = 0 := by simp [cum, columnWords]

@[simp] theorem cum_empty (n : ℕ) : cum (some []) n = 1 := by
  rw [cum_recurrence]
  simp [column]

@[simp] theorem cum_zero (X : Word) : cum (some X) 0 = 1 := by
  simp [cum_recurrence]

theorem cum_rank_mono (X : Option Word) : Monotone (cum X) := by
  intro n m h
  cases X with
  | none => simp
  | some X =>
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro U hm
      exact mem_wordsAtMost.mpr ⟨(mem_wordsAtMost.mp hm).1,
        (mem_wordsAtMost.mp hm).2.trans h⟩

theorem cum_column_mono {U V : Option Word} (h : ColumnLE U V) (n : ℕ) :
    cum U n ≤ cum V n := by
  cases U with
  | none => simpa using cum_nonneg V n
  | some U =>
      obtain ⟨W, rfl, hs⟩ := h U rfl
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro Z hm
      obtain ⟨hf, hw⟩ := mem_wordsAtMost.mp hm
      exact mem_wordsAtMost.mpr ⟨fits_of_suffix hs hf, hw⟩

private theorem column_shorter {d : ℕ} {X Y : Word} (h : column d X = some Y) :
    Y.length < X.length := by
  obtain ⟨P, a, rfl, _, _⟩ := (column_eq_some_iff d X Y).mp h
  simp only [List.length_append, List.length_cons]
  omega

theorem cum_cons_sub (a : ℕ) (X : Word) (n : ℕ) :
    cum (some (a :: X)) n - cum (some X) n =
      ∑ d ∈ Finset.range n, if d < a then
        cum (some X) (n - 1 - d) - cum (column d X) (n - 1 - d) else 0 := by
  rw [cum_recurrence, cum_recurrence X, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d < a <;> simp [column, hd]

/-- The ordinary rank as the difference of cumulative counts, with C(-1) = 0. -/
def rank (X : Option Word) : ℕ → ℚ
  | 0 => cum X 0
  | n + 1 => cum X (n+1) - cum X n

private theorem cum_recurrence_reverse (X : Word) (n : ℕ) :
    cum (some X) n = 1 + ∑ j ∈ Finset.range n, cum (column (n-1-j) X) j := by
  rw [cum_recurrence, ← Finset.sum_range_reflect
    (fun j => cum (column (n-1-j) X) j) n]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Finset.mem_range.mp hd
  congr 2
  omega

/-- In a word of weight n + 1 the suffix after the first part has weight j ≤ n. -/
theorem rank_recurrence (X : Word) (n : ℕ) :
    rank (some X) (n+1) = ∑ j ∈ Finset.range (n+1), rank (column (n-j) X) j := by
  rw [rank, cum_recurrence_reverse X (n+1), cum_recurrence_reverse X n,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, rank]
  -- Align the two sums, retaining the rank-zero term.
  rw [add_sub_add_left_eq_sub, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show n - (j + 1) = n - 1 - j by omega]

/-- Zero-based indexing: ratio X n is the cumulative ratio into degree n + 1. -/
def ratio (X : Word) (n : ℕ) : ℚ := cum (some X) (n+1) / cum (some X) n

theorem ratio_mul_cum (X : Word) (n : ℕ) :
    ratio X n * cum (some X) n = cum (some X) (n+1) :=
  div_mul_cancel₀ _ (cum_pos X n).ne'

private theorem column_sublist {d : ℕ} (X : Word) :
    ColumnLE (column d X) (some X) := fun _ h => ⟨X, rfl, column_suffix h⟩

private theorem cum_div_cons (X : Word) (a n : ℕ) :
    cum (some (a :: X)) n / cum (some X) n =
      1 + ∑ d ∈ Finset.range n, if d < a then
        (cum (some X) (n-1-d) / cum (some X) n) *
          (1 - cum (column d X) (n-1-d) / cum (some X) (n-1-d)) else 0 := by
  calc
    _ = 1 + (cum (some (a :: X)) n - cum (some X) n) / cum (some X) n := by
      rw [sub_div, div_self (cum_pos X n).ne']
      ring
    _ = _ := by
      rw [cum_cons_sub, div_eq_mul_inv, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      split_ifs
      · field_simp [(cum_pos X n).ne', (cum_pos X (n-1-d)).ne']
      · simp

private theorem fraction_mono {X : Word} (mono : Antitone (ratio X)) {n d : ℕ}
    (hd : d < n) :
    cum (some X) (n-1-d) / cum (some X) n ≤
      cum (some X) (n+1-1-d) / cum (some X) (n+1) := by
  have h := (div_le_div_iff₀ (cum_pos X n) (cum_pos X (n-1-d))).mp
    (mono (show n-1-d ≤ n by omega))
  rw [show n+1-1-d = (n-1-d)+1 by omega]
  exact (div_le_div_iff₀ (cum_pos X _) (cum_pos X _)).mpr <|
    by simpa only [mul_comm] using h

private theorem column_fraction_antitone {X : Word}
    (suffix_cmp : ∀ Y : Word, Y <:+ X → ∀ n, ratio Y n ≤ ratio X n)
    (d m : ℕ) :
    cum (column d X) (m+1) / cum (some X) (m+1) ≤
      cum (column d X) m / cum (some X) m := by
  cases h : column d X with
  | none => simp
  | some Y =>
      have h' := (div_le_div_iff₀ (cum_pos Y m) (cum_pos X m)).mp
        (suffix_cmp Y (column_suffix h) m)
      exact (div_le_div_iff₀ (cum_pos X (m+1)) (cum_pos X m)).mpr <|
        by simpa only [mul_comm] using h'

private theorem ratio_cons (a : ℕ) (X : Word)
    (growth : Antitone (ratio X))
    (suffix_cmp : ∀ Y : Word, Y <:+ X → ∀ n, ratio Y n ≤ ratio X n) (n : ℕ) :
    ratio X n ≤ ratio (a :: X) n := by
  let term (j d : ℕ) : ℚ := if d < a then
    (cum (some X) (j-1-d) / cum (some X) j) *
      (1 - cum (column d X) (j-1-d) / cum (some X) (j-1-d)) else 0
  have hnon (j d : ℕ) : 0 ≤ term j d := by
    unfold term
    split_ifs
    · apply mul_nonneg (div_nonneg (cum_nonneg _ _) (cum_nonneg _ _))
      exact sub_nonneg.mpr ((div_le_one₀ (cum_pos X _)).mpr
        (cum_column_mono (column_sublist X) _))
    · rfl
  have hterm (d : ℕ) (hd : d ∈ Finset.range n) : term n d ≤ term (n+1) d := by
    have hd' := Finset.mem_range.mp hd
    unfold term
    split_ifs
    · apply mul_le_mul (fraction_mono growth hd') _ _
        (div_nonneg (cum_nonneg _ _) (cum_nonneg _ _))
      · rw [show n+1-1-d = (n-1-d)+1 by omega]
        exact sub_le_sub_left (column_fraction_antitone suffix_cmp d _) 1
      · exact sub_nonneg.mpr ((div_le_one₀ (cum_pos X _)).mpr
          (cum_column_mono (column_sublist X) _))
    · rfl
  have hsum : (∑ d ∈ Finset.range n, term n d) ≤ ∑ d ∈ Finset.range (n+1), term (n+1) d := by
    rw [Finset.sum_range_succ]
    exact (Finset.sum_le_sum hterm).trans (le_add_of_nonneg_right (hnon _ _))
  have hdiv :
      cum (some (a :: X)) n / cum (some X) n ≤
        cum (some (a :: X)) (n+1) / cum (some X) (n+1) := by
    rw [cum_div_cons, cum_div_cons]
    exact add_le_add_right hsum 1
  have hcross := (div_le_div_iff₀ (cum_pos X _) (cum_pos X _)).mp hdiv
  exact (div_le_div_iff₀ (cum_pos X _) (cum_pos (a :: X) _)).mpr <|
    by simpa only [mul_comm] using hcross

private theorem suffix_cons_cases {X Y : Word} {a : ℕ} (h : Y <:+ a :: X) :
    Y = a :: X ∨ Y <:+ X := by
  obtain ⟨P, hP⟩ := h
  cases P with
  | nil => exact Or.inl hP
  | cons p P => exact Or.inr ⟨P, (List.cons.inj hP).2⟩

/-- The tilted cumulative values, including degree zero at the head of the sum. -/
private def tilt (l : ℚ) (X : Option Word) : ℕ → ℚ
  | 0 => cum X 0
  | n + 1 => cum X (n+1) - l * cum X n

private theorem tilt_succ_factor (l : ℚ) (X : Word) (n : ℕ) :
    tilt l (some X) (n+1) = (ratio X n - l) * cum (some X) n := by
  rw [tilt, sub_mul, ratio_mul_cum]

private theorem tilt_max_mono {l : ℚ} {A B : Option Word}
    (nested : ColumnLE A B)
    (hcmp : ∀ U V : Word, A = some U → B = some V → U <:+ V →
      ∀ n, ratio U n ≤ ratio V n) (j : ℕ) :
    max (tilt l A j) 0 ≤ max (tilt l B j) 0 := by
  cases A with
  | none => cases j <;> simp [tilt]
  | some U =>
      obtain ⟨V, rfl, hs⟩ := nested U rfl
      cases j with
      | zero => simp [tilt]
      | succ n =>
          by_cases h : tilt l (some U) (n+1) ≤ 0
          · simpa only [max_eq_right h] using le_max_right (tilt l (some V) (n+1)) 0
          · rw [max_eq_left (le_of_not_ge h)]
            apply le_trans _ (le_max_left _ _)
            have hf : 0 ≤ ratio U n - l := by
              rw [tilt_succ_factor] at h
              exact le_of_lt ((mul_pos_iff_of_pos_right (cum_pos U n)).mp (lt_of_not_ge h))
            rw [tilt_succ_factor, tilt_succ_factor]
            exact mul_le_mul (sub_le_sub_right (hcmp U V rfl rfl hs n) l)
              (cum_column_mono nested n) (cum_nonneg _ _) (hf.trans
                (sub_le_sub_right (hcmp U V rfl rfl hs n) l))

private theorem tilt_negative_step {l : ℚ} {A : Option Word}
    (hmono : ∀ U, A = some U → Antitone (ratio U)) (j : ℕ)
    (h : tilt l A j < 0) : tilt l A (j+1) ≤ tilt l A j := by
  cases A with
  | none => cases j <;> simp [tilt] at h
  | some U =>
      cases j with
      | zero => exact (not_lt_of_ge (cum_nonneg _ _) h).elim
      | succ n =>
          rw [tilt_succ_factor] at h
          rw [tilt_succ_factor, tilt_succ_factor]
          have hf := (mul_pos_iff_of_pos_right (cum_pos U n)).mp
            (show 0 < (-(ratio U n - l)) * cum (some U) n by rwa [neg_mul, neg_pos])
          calc
            _ ≤ (ratio U n - l) * cum (some U) (n+1) :=
              mul_le_mul_of_nonneg_right
                (sub_le_sub_right (hmono U rfl (Nat.le_succ n)) _) (cum_nonneg _ _)
            _ ≤ _ := mul_le_mul_of_nonpos_left (cum_rank_mono _ (Nat.le_succ n))
              (neg_nonneg.mp hf.le)

private def tiltDelta (l : ℚ) (X : Option Word) : ℕ → ℚ
  | 0 => tilt l X 0
  | n + 1 => tilt l X (n+1) - tilt l X n

private theorem tiltDelta_succ (l : ℚ) (X : Option Word) (n : ℕ) :
    tiltDelta l X (n+1) = rank X (n+1) - l * rank X n := by
  cases n <;> simp only [tiltDelta, tilt, rank] <;> ring

private theorem telescoping_bound (l : ℚ) (A : ℕ → Option Word)
    (up : ∀ j, max (tilt l (A j) j) 0 ≤ max (tilt l (A (j+1)) j) 0)
    (down : ∀ j, tilt l (A (j+1)) j < 0 →
      tilt l (A (j+1)) (j+1) ≤ tilt l (A (j+1)) j) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), tiltDelta l (A j) j) ≤ max (tilt l (A n) n) 0 := by
  induction n with
  | zero => simp [tiltDelta]
  | succ n ih =>
      rw [Finset.sum_range_succ, tiltDelta]
      have h := ih.trans (up n)
      by_cases hn : tilt l (A (n+1)) n < 0
      · rw [max_eq_right hn.le] at h
        linarith [down n hn, le_max_right (tilt l (A (n+1)) (n+1)) 0]
      · rw [max_eq_left (le_of_not_gt hn)] at h
        linarith [le_max_left (tilt l (A (n+1)) (n+1)) 0]

private theorem tilted_rank_recurrence (l : ℚ) (X : Word) (n : ℕ) :
    rank (some X) (n+2) - l * rank (some X) (n+1) =
      ∑ j ∈ Finset.range (n+2), tiltDelta l (column (n+1-j) X) j := by
  rw [show n+2 = (n+1)+1 by omega, rank_recurrence X (n+1), rank_recurrence X n,
    Finset.sum_range_succ' (f := fun j => rank (column (n+1-j) X) j),
    Finset.sum_range_succ' (f := fun j => tiltDelta l (column (n+1-j) X) j)]
  simp only [Nat.sub_zero, tiltDelta_succ]
  change _ - _ = _ + rank (column (n+1) X) 0
  rw [add_sub_right_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show n+1-(j+1) = n-j by omega]

private theorem ratio_rank_step (X : Word)
    (hsmall : ∀ U : Word, U.length < X.length →
      Antitone (ratio U) ∧ (∀ V, V <:+ U → ∀ n, ratio V n ≤ ratio U n))
    (hcmp : ∀ U, U <:+ X → ∀ n, ratio U n ≤ ratio X n) (n : ℕ) :
    ratio X (n+1) ≤ ratio X n := by
  let l := ratio X n
  let A (j : ℕ) := column (n+1-j) X
  have hend : max (tilt l (some X) (n+1)) 0 = 0 := by
    rw [tilt_succ_factor]
    simp [l]
  have hup (j : ℕ) : max (tilt l (A j) j) 0 ≤ max (tilt l (A (j+1)) j) 0 := by
    apply tilt_max_mono (column_order (by omega : n+1-(j+1) ≤ n+1-j) X)
    intro U V hU hV hs
    exact (hsmall V (column_shorter hV)).2 U hs
  have hdown (j : ℕ) : tilt l (A (j+1)) j < 0 →
      tilt l (A (j+1)) (j+1) ≤ tilt l (A (j+1)) j := by
    exact tilt_negative_step (fun U h => (hsmall U (column_shorter h)).1) j
  have hlast : max (tilt l (A (n+1)) (n+1)) 0 ≤ 0 := by
    have h := tilt_max_mono (l := l) (column_sublist (d := n+1-(n+1)) X)
      (by
        intro U V hU hV hs
        cases hV
        exact hcmp U hs) (n+1)
    exact h.trans_eq hend
  have hd : rank (some X) (n+2) - l * rank (some X) (n+1) ≤ 0 := by
    rw [tilted_rank_recurrence]
    exact (telescoping_bound l A hup hdown (n+1)).trans hlast
  change cum (some X) (n+2) / cum (some X) (n+1) ≤ l
  apply (div_le_iff₀ (cum_pos X _)).mpr
  simp only [rank] at hd
  linarith [show l * cum (some X) n = cum (some X) (n+1) from ratio_mul_cum X n]

/-- Cumulative ratios are antitone in rank and monotone under extension at the front. -/
theorem ratio_comparison (X : Word) :
    Antitone (ratio X) ∧ (∀ Y, Y <:+ X → ∀ n, ratio Y n ≤ ratio X n) := by
  induction k : X.length using Nat.strong_induction_on generalizing X with
  | ind k ih =>
      have small (Y : Word) (hy : Y.length < X.length) :=
        ih Y.length (by omega) Y rfl
      cases X with
      | nil =>
          refine ⟨fun n m _ => by simp [ratio], ?_⟩
          intro Y hs n
          have : Y = [] := by simpa using hs
          subst Y
          rfl
      | cons a X =>
          have hX := small X (by simp)
          have hcmp (Y : Word) (hs : Y <:+ a :: X) (n : ℕ) :
              ratio Y n ≤ ratio (a :: X) n := by
            rcases suffix_cons_cases hs with rfl | hs
            · rfl
            · exact (hX.2 Y hs n).trans (ratio_cons a X hX.1 hX.2 n)
          exact ⟨antitone_nat_of_succ_le (ratio_rank_step (a :: X) small hcmp), hcmp⟩

end Vatter
