module

public import ClosingSplit
public import Payment
public import TernaryGaps

/-! Exposing each ternary gap at a maximum of the same host. -/

@[expose] public section

namespace Vatter

open Set VatterTernary

/-- Binary bounds give positivity of each part. -/
theorem IsBinary.positive {H : Word} (h : IsBinary H) : PositiveHost H := by
  intro a ha
  rcases h a ha with rfl | rfl <;> decide

/-- Joining binary gaps with threes preserves positivity. -/
theorem positive_of_joinGaps {gs : List Word} (h : ∀ H ∈ gs, IsBinary H) :
    PositiveHost (joinGaps gs) := by
  induction gs with
  | nil => simp [joinGaps, PositiveHost]
  | cons G gs ih =>
    have hG := (h G (by simp)).positive
    cases gs with
    | nil => exact hG
    | cons H hs =>
      have ht := ih (fun U hu => h U (List.mem_cons_of_mem _ hu))
      exact List.forall_mem_append.mpr ⟨hG, List.forall_mem_cons.mpr ⟨by decide, ht⟩⟩

/-- Every binary gap in a failed ternary host has two rank-two words. -/
theorem SplitFailure.exposed_gap_rank_two {b : ℝ} {k : ℕ} {X T : Word}
    (hF : SplitFailure 3 b T k) (hb : b ∈ Icc 0 1) (hL : LighterHypotheses X)
    {gs : List Word} (he : joinGaps gs = T) (hbin : ∀ H ∈ gs, IsBinary H)
    (hlen : 2 ≤ gs.length) (hw : T.sum ≤ X.sum) {Y : Word} (hY : Y ∈ gs) :
    profile (some Y) 2 = 2 := by
  obtain ⟨hs, _, hperm, hsum, hseries⟩ := expose_gap_at_end hY hlen hbin
  rw [he] at hsum hseries
  have hbin' : ∀ G ∈ hs, IsBinary G := fun G hG =>
    hbin G (hperm.symm.subset (List.mem_append.mpr (Or.inl hG)))
  have hY₃ : Bounded 3 Y := fun a ha => ((hbin Y hY).bounded a ha).trans (by decide)
  have hYp := (hbin Y hY).positive
  obtain ⟨_, _, _, hncY⟩ := (hF.transport hseries).nonconstant_orders (by decide) hb hL
    (joinGaps_bounded hbin') hY₃ (positive_of_joinGaps hbin') hYp (hsum.symm.trans_le hw)
  exact profile_two_nonconstant hYp hncY

/-- All decompositions of the left arm into binary gaps inherit the full host's gap property. -/
theorem SplitFailure.paymentGaps_left {b : ℝ} {k : ℕ} {X H Y : Word}
    (hF : SplitFailure 3 b (H ++ 3 :: Y) k) (hb : b ∈ Icc 0 1) (hL : LighterHypotheses X)
    (hHn : H ≠ []) (hY : IsBinary Y) (hw : (H ++ 3 :: Y).sum ≤ X.sum) :
    PaymentTernaryGaps H := by
  intro gs he hbin G hG
  have hn : gs ≠ [] := by rintro rfl; exact hHn he.symm
  apply hF.exposed_gap_rank_two hb hL (gs := gs ++ [Y])
    (by rw [joinGaps_snoc hn, he]) ?_ ?_ hw (List.mem_append.mpr (Or.inl hG))
  · exact List.forall_mem_append.mpr ⟨hbin, by simpa using hY⟩
  · cases gs <;> simp_all

/-- A binary arm has only itself as a gap in any nonempty ternary decomposition. -/
theorem IsBinary.paymentGaps {Y : Word} (hY : IsBinary Y) (hr : profile (some Y) 2 = 2) :
    PaymentTernaryGaps Y := by
  intro gs he _ G hG
  cases gs with
  | nil => simp at hG
  | cons H hs =>
    cases hs with
    | nil =>
      simpa only [List.mem_singleton.mp hG, show H = Y from he] using hr
    | cons K ks =>
      have h : 3 ∈ Y := he ▸ (by simp [joinGaps])
      have := hY 3 h
      omega

end Vatter
