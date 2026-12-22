module

public import ClosingMain
public import BinaryGeometric

/-! Strong induction on the host's total weight, proving (O) and (G) together. -/

@[expose] public section

namespace Vatter

open Set

/-- Every positive host satisfies the ordinary determinant and all ceiling sign rules. -/
theorem ordinary_and_geometric (X : Word) (hXp : PositiveHost X) :
    OrdinaryCondition X ∧
      ∀ M : ℕ, 3 ≤ M → Bounded M X → ∀ b ∈ Icc (0 : ℝ) 1,
        SmoothedOrder b (pathRate b) (pathCorrection M b) (some X) := by
  induction w : X.sum using Nat.strong_induction_on generalizing X with
  | ind w ih =>
    have hL : LighterHypotheses X :=
      ⟨fun T hTp hwT => (ih T.sum (by omega) T hTp rfl).1,
        fun T hTp hwT => (ih T.sum (by omega) T hTp rfl).2⟩
    by_cases hc : ConstantProfile X
    · exact ⟨hc.ordinary, fun _ _ _ _ hb =>
        hc.smoothedOrder hb.1 (VatterArmSigns.pathRate_ge_one hb.1)⟩
    by_cases hB : Bounded 2 X
    · have hbin : IsBinary X := by
        intro a ha
        have h₁ := hXp a ha
        have h₂ := hB a ha
        omega
      exact ⟨binary_ordinary X hbin, fun _ hM _ _ hb =>
        path_lift_ceiling (by decide : 2 ≤ 3) hM (fun _ hz => binary_geometric X hbin hz) hb⟩
    have hn : X ≠ [] := fun he => hc (he ▸ constantProfile_empty)
    obtain ⟨M, hM⟩ := Option.ne_none_iff_exists'.mp (List.max?_eq_none_iff.not.mpr hn)
    obtain ⟨hm, hBound⟩ := List.max?_eq_some_iff.mp hM
    have hm₃ : 3 ≤ M := by
      by_contra! h
      exact hB (fun a ha => (hBound a ha).trans (by omega))
    have hNo (b : ℝ) (hb : b ∈ Icc 0 1) (k : ℕ) (hF : SplitFailure M b X k) : False :=
      hF.false_at_max hm₃ hb hL hXp hBound hm le_rfl
    have hG (b : ℝ) (hb : b ∈ Icc 0 1) :
        SmoothedOrder b (pathRate b) (pathCorrection M b) (some X) :=
      fun k hk hneg => le_of_not_gt fun hpos => hNo b hb k (.geometric hk hneg hpos)
    refine ⟨?_, fun N _ hN _ hb => path_lift_ceiling (by omega) (hN M hm) hG hb⟩
    intro n hn
    by_contra! hdet
    exact hNo 0 ⟨le_rfl, zero_le_one⟩ (n + 2)
      (.ordinary rfl ⟨by omega, hn, hdet⟩)

/-- The unconditional ordinary assertion for positive hosts. -/
theorem ordinary_of_positive (X : Word) (hX : PositiveHost X) : OrdinaryCondition X :=
  (ordinary_and_geometric X hX).1

/-- The unconditional geometric sign rule at every permitted ceiling. -/
theorem geometric_of_positive (X : Word) (hX : PositiveHost X) {M : ℕ}
    (hM : 3 ≤ M) (hBound : Bounded M X) {b : ℝ} (hb : b ∈ Icc 0 1) :
    SmoothedOrder b (pathRate b) (pathCorrection M b) (some X) :=
  (ordinary_and_geometric X hX).2 M hM hBound b hb

end Vatter
