module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.GroupWithZero.Nat

/-!
# Vatter's Conjecture 2.6 on generalised subword order

A positive word fits the host if its letters can be bounded by letters at strictly
increasing host positions. Its rank is the sum of its letters. The right fold below
constructs the finite set of fitting words. At each position it either skips that
position or prepends one of its possible positive letters. Finite-set union counts
a word with multiple embeddings only once. The host may be empty.
-/

public section

namespace Vatter

/-- The numbers of distinct fitting words by total weight are weakly unimodal. -/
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
  sorry

end Vatter
