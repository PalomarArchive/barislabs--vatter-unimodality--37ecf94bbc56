module

public import Tilts
public import ClosingInduction

/-! Unconditional Section 10 consequences for positive hosts. -/

@[expose] public section


namespace Vatter

/-- The exact scales for rank-unimodality of a positive host after geometric rescaling. -/
theorem geometricRanks_unimodal_iff {X : Word} (hX : PositiveHost X) {q : ℝ} (hq : 0 ≤ q) :
    RankUnimodal (geometricRanks X q) ↔ ConstantProfile X ∨ q ≤ 1/2 ∨ 1 ≤ q :=
  geometricRanks_unimodal_iff_of_ordinary hX (ordinary_of_positive X hX) hq

/-- Positive nondecreasing log-concave weights preserve unimodality on a positive host. -/
theorem weightedRanks_unimodal {X : Word} (hX : PositiveHost X)
    (w : ℕ → ℝ) (hw : ∀ i ≤ X.sum, 0 < w i)
    (hmono : ∀ i < X.sum, w i ≤ w (i+1))
    (hlog : ∀ i, i+2 ≤ X.sum → w i*w (i+2) ≤ (w (i+1))^2) :
    RankUnimodal (weightedRanks X w) :=
  weightedRanks_unimodal_of_ordinary X (ordinary_of_positive X hX) w hw hmono hlog

/-- The reverse of a positive host's fitting profile is barrier log-concave. -/
theorem barrierLogConcave_reverse_profile {X : Word} (hX : PositiveHost X) :
    BarrierLogConcave X.sum (reverseRanks X.sum (profile (some X))) :=
  barrierLogConcave_reverse_profile_of_ordinary X (ordinary_of_positive X hX)

end Vatter
