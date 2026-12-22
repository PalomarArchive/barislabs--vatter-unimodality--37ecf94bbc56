module

public import FittingRanks

/-!
Independent checks of the indexing and cardinality conventions in Lemma 2.1.
Only the supplied compiled modules are imported.
-/

@[expose] public section


namespace Review
open Vatter

/-- The exact weight fibre uses positive entries on a sublist of the host. -/
theorem fibre_iff (U X : Word) (k : ℕ) :
    U ∈ wordsOfWeight X k ↔
      (∃ V, V.Sublist X ∧ List.Forall₂ (fun d c => 0 < d ∧ d ≤ c) U V) ∧ U.sum = k := by
  rw [mem_wordsOfWeight, fits_iff_sublist]

def f (X : Word) (k : ℕ) : ℚ := (wordsOfWeight X k).card
def C (X : Word) (k : ℕ) := ∑ i ∈ Finset.range (k + 1), f X i
def ell (X : Word) (i : ℕ) := C X i / C X (i - 1)

/-- The coefficient definition of cumulative count in the paper. -/
theorem cum_sum (X : Word) (k : ℕ) : cum (some X) k = C X k := by
  unfold C
  induction k with
  | zero =>
      rw [Finset.sum_range_one]
      exact rank_eq_card X 0
  | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      change _ = _ + ((wordsOfWeight X (k + 1)).card : ℚ)
      rw [← rank_eq_card, rank]
      ring

theorem ell_succ (X : Word) (n : ℕ) : ell X (n+1) = ratio X n := by
  simp [ell, ratio, cum_sum]

/-- All four inequalities, stated with the one-based ratios and explicit rank sums. -/
theorem lemma21 (X : Word) :
    (∀ i j, 1 ≤ i → i ≤ j → ell X j ≤ ell X i) ∧
    (∀ Y, Y <+: X → ∀ i, 1 ≤ i → ell Y i ≤ ell X i) ∧
    (∀ i, 1 ≤ i → ell X i ∈ Set.Icc (1 : ℚ) 2) ∧
    (∀ i, 2 ≤ i → f X i ≤ ell X i * f X (i-1)) := by
  obtain ⟨decreasing, prefix_order, interval, bound⟩ := cumulative_comparison X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hij
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [ell_succ, ell_succ]
    exact decreasing (by omega)
  · intro Y h i hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [ell_succ, ell_succ]
    exact prefix_order Y h i
  · intro i hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [ell_succ]
    exact interval i
  · intro i hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i-2, by omega⟩
    simpa [f, ell_succ, rank_eq_card] using bound n

/-- Equivalent denominator-free log-concavity at the first and all later centres. -/
theorem cumulative_lc (X : Word) (n : ℕ) :
    C X (n + 2) * C X n ≤ C X (n+1) ^ 2 := by
  have cmp := (cumulative_comparison X).1 (Nat.le_succ n)
  have hc := (div_le_div_iff₀ (cum_pos X (n+1)) (cum_pos X n)).mp cmp
  simpa [cum_sum, sq] using hc

example : wordsOfWeight [2,1,2] 2 = {[1,1], [2]} := by decide
example : (wordsOfWeight [2,1,2] 2).card = 2 := by decide
example : wordsOfWeight [] 0 = {[]} := by decide
example : wordsOfWeight [] 1 = ∅ := by decide
example : wordsOfWeight [0,0] 0 = {[]} := by decide
example : wordsOfWeight [0,0] 1 = ∅ := by decide
example : wordsOfWeight [2] 3 = ∅ := by decide
example : wordsOfWeight [2] 2 = {[2]} := by decide
example : lastPrefix 1 [2,0,1] = some [] := by decide
example : lastPrefix 1 [2,1,2,1] = some [2,1] := by decide
example : lastPrefix 2 [2,1,2] = none := by decide
example (n : ℕ) : rank none n = 0 := by cases n <;> simp [rank]
example (n : ℕ) : 0 < C [] n := by rw [← cum_sum]; exact cum_pos [] _
example (n : ℕ) : ratio [] n = 1 := by simp [ratio]

#print axioms Review.fibre_iff
#print axioms Review.cum_sum
#print axioms Review.ell_succ
#print axioms Review.lemma21
#print axioms Review.cumulative_lc

end Review
