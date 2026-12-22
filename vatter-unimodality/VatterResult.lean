module

public import ClosingInduction

/-!
# Unimodality of the rank counts under generalised subword order

The rank is the sum of the parts. Increasing host positions and coordinatewise
bounds determine which positive words fit. Cardinalities count each word once.
-/

@[expose] public section

namespace Vatter

/-- The exact fibre of distinct fitting lists at a fixed total weight. -/
theorem mem_rank_fibre_iff {X U : Word} {n : ℕ} :
    U ∈ wordsOfWeight X n ↔
      (∃ V, V.Sublist X ∧ List.Forall₂ (fun d c => 0 < d ∧ d ≤ c) U V) ∧ U.sum = n := by
  rw [mem_wordsOfWeight, fits_iff_sublist]

/-- The rank counts are positive precisely on the full weight interval. -/
theorem wordsOfWeight_card_pos_iff (X : Word) (n : ℕ) :
    0 < (wordsOfWeight X n).card ↔ n ≤ X.sum := by
  simpa only [profile_eq_card, Nat.cast_pos] using profile_pos_iff X n

/-- The empty word gives the unique contribution at weight zero. -/
theorem wordsOfWeight_card_zero (X : Word) : (wordsOfWeight X 0).card = 1 := by
  simpa only [profile_eq_card, Nat.cast_eq_one] using profile_zero X

/-- The ordinary determinant inequality for the natural cardinalities. -/
theorem wordsOfWeight_ordinary (X : Word) (hX : PositiveHost X) (k : ℕ) (hk : 2 ≤ k)
    (hn : (wordsOfWeight X k).card ≤ (wordsOfWeight X (k - 1)).card) :
    (wordsOfWeight X (k - 1)).card * (wordsOfWeight X (k + 1)).card ≤
      (wordsOfWeight X k).card ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hn' : profile (some X) (n + 2) ≤ profile (some X) (n + 1) := by
    rw [profile_eq_card, profile_eq_card]
    exact_mod_cast hn
  have h := ordinary_of_positive X hX n hn'
  simp only [profile_eq_card] at h
  exact_mod_cast h

/-- The distinct fitting lists by total weight have weakly unimodal natural counts. -/
theorem wordsOfWeight_unimodal (X : Word) (hX : PositiveHost X) :
    ∃ peak : ℕ, peak ≤ X.sum ∧
      (∀ k < peak, (wordsOfWeight X k).card ≤ (wordsOfWeight X (k + 1)).card) ∧
      (∀ k ≥ peak, k < X.sum → (wordsOfWeight X (k + 1)).card ≤ (wordsOfWeight X k).card) := by
  obtain ⟨peak, hinc, hdec⟩ := unimodal_of_ordinary X (ordinary_of_positive X hX)
  have hpeak : peak ≤ X.sum := by
    by_contra! h
    have hi := hinc X.sum h
    rw [(profile_eq_zero_iff X _).mpr (Nat.lt_succ_self _)] at hi
    exact (profile_pos_iff X _).2 le_rfl |>.not_ge hi
  simp only [profile_eq_card, Nat.cast_le] at hinc hdec
  exact ⟨peak, hpeak, hinc, fun k hk _ => hdec k hk⟩

/-- The recursive finite downset agrees with the explicit right fold. -/
theorem words_eq_fold (w : List ℕ) :
    words w = w.foldr
      (fun part tails => tails ∪ (Finset.range part).biUnion
        (fun offset => tails.image (fun u => (offset + 1) :: u))) {[]} := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [words, List.foldr_cons, ← ih]

/-- The same natural-count theorem stated directly for the folded downset. -/
theorem fold_rank_unimodal :
    ∀ w : List ℕ, (∀ part ∈ w, 0 < part) →
      let downset : Finset (List ℕ) :=
        w.foldr
          (fun part tails =>
            tails ∪ (Finset.range part).biUnion
              (fun offset => tails.image (fun u => (offset + 1) :: u)))
          {[]}
      let rankCount : ℕ → ℕ :=
        fun rank => (downset.filter (fun u => u.sum = rank)).card
      ∃ peak : ℕ, peak ≤ w.sum ∧
        (∀ rank : ℕ, rank < peak → rankCount rank ≤ rankCount (rank + 1)) ∧
        (∀ rank : ℕ, peak ≤ rank → rank < w.sum → rankCount (rank + 1) ≤ rankCount rank) := by
  intro w hw
  dsimp only
  rw [← words_eq_fold]
  exact wordsOfWeight_unimodal w hw

end Vatter
