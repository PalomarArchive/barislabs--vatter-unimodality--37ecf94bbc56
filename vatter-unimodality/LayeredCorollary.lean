module

public import LayeredPatterns
public import ClosingInduction

/-! The layered-permutation corollary of the checked main theorem. -/

@[expose] public section


namespace Vatter

/-- The distinct patterns of the layered list of a positive composition have unimodal counts. -/
theorem layered_patterns_unimodal (X : Word) (hX : PositiveHost X) :
    NatRankUnimodal (fun k => (layeredPatterns (layerSeq X) k).card) :=
  layered_unimodal_of_ordinary ⟨X, hX, rfl⟩ ordinary_of_positive

/-- The principal downset of a layered permutation has a peak within its length. -/
theorem layered_permutation_rank_unimodal {P : List ℕ} (hP : LayeredPermutation P) :
    ∃ peak ≤ P.length,
      (∀ k < peak, (layeredPatterns P k).card ≤ (layeredPatterns P (k + 1)).card) ∧
      ∀ k ≥ peak, (layeredPatterns P (k + 1)).card ≤ (layeredPatterns P k).card :=
  layered_peak_le_length hP (layered_unimodal_of_ordinary hP ordinary_of_positive)

end Vatter

#print axioms Vatter.layered_patterns_unimodal
#print axioms Vatter.layered_permutation_rank_unimodal

