module

public import EarlyEnd
public import Mathlib.Data.List.Induction

/-! Propagating the early range along the right arm, and the two resulting cuts. -/

@[expose] public section


namespace Vatter

open Set

theorem positive_max_split {M : ℕ} (hM : 0 < M) {H Y : Word}
    (hH : PositiveHost H) (hY : PositiveHost Y) : PositiveHost (H ++ M :: Y) :=
  List.forall_mem_append.mpr ⟨hH, List.forall_mem_cons.mpr ⟨hM, hY⟩⟩

theorem bounded_max_split {M : ℕ} {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y) :
    Bounded M (H ++ M :: Y) :=
  List.forall_mem_append.mpr ⟨hH, List.forall_mem_cons.mpr ⟨le_rfl, hY⟩⟩

private theorem lastPrefix_proper {d : ℕ} {T P : Word} (hP : lastPrefix d T = some P) :
    P <+: T ∧ P.length < T.length := by
  obtain ⟨a, Y, rfl, _, _⟩ := (lastPrefix_eq_some_iff d T P).mp hP
  exact ⟨List.prefix_append _ _, by simp⟩

private theorem column_of_lastPrefix {d : ℕ} {T P : Word} (hP : lastPrefix d T = some P) :
    column d T.reverse = some P.reverse := by
  simpa [lastPrefix, Function.comp_def] using congrArg (Option.map List.reverse) hP

/-- A larger required part moves the last eligible position weakly to the left. -/
theorem lastPrefix_nested {d e : ℕ} (hde : d ≤ e) {P Q T : Word}
    (hP : lastPrefix d T = some P) (hQ : lastPrefix e T = some Q) : Q <+: P := by
  obtain ⟨V, hV, hs⟩ := column_order hde T.reverse Q.reverse (column_of_lastPrefix hQ)
  rw [column_of_lastPrefix hP, Option.some.injEq] at hV
  simpa [← hV] using hs

theorem lastPrefix_split {M d : ℕ} (hd : d < M) (H Y : Word) :
    lastPrefix d (H ++ M :: Y) =
      (lastPrefix d Y).elim (some H) (fun P => some (H ++ M :: P)) := by
  rw [show H ++ M :: Y = (H ++ [M]) ++ Y by simp, lastPrefix_append,
    lastPrefix_snoc_of_lt H hd]
  cases lastPrefix d Y <;> simp

private theorem lastPrefix_some_of_max {M d : ℕ} (hd : d < M) (H Y : Word) :
    ∃ P, lastPrefix d (H ++ M :: Y) = some P := by
  rw [lastPrefix_split hd]
  cases lastPrefix d Y <;> simp

/-- The smoothed test cannot increase through the cut on the left arm plus the ceiling. -/
theorem early_decay_max_split {M : ℕ} (hM : 3 ≤ M) {X H Y : Word}
    (hL : LighterHypotheses X) (hH : Bounded M H) (hY : Bounded M Y)
    (hHp : PositiveHost H) (hYp : PositiveHost Y) (hHn : H ≠ [])
    (hw : (H ++ M :: Y).sum ≤ X.sum) {b : ℝ} (hb : b ∈ Icc 0 1)
    {i : ℕ} (hi : 2 ≤ i) (hiP : i ≤ pathCut M b H + M)
    (hn : pathCoeff M b (some (H ++ M :: Y)) i ≤ 0) :
    pathCoeff M b (some (H ++ M :: Y)) (i + 1) ≤ pathCoeff M b (some (H ++ M :: Y)) i := by
  have hHsum : H.sum < X.sum := by simp at hw; omega
  have hHG := hL.geometric H hHp hHsum M hM hH b hb
  have hδ := pathDelta_bounds hb
  have hl : b ≤ pathRate b := by linarith only [show (13 : ℝ) / 20 ≤ pathRate b - b from hδ.1]
  have hγ := pathCorrection_nonneg (by omega : 2 ≤ M) hb
  induction hm : Y.length using Nat.strong_induction_on generalizing Y i with
  | ind m ih =>
      by_cases hYe : Y = []
      · subst Y
        exact early_decay_end hM hH (hHp.sum_pos hHn) hb hHG hi hiP hn
      by_cases hiM : i ≤ M
      · exact early_decay_through_ceiling hM hi hiM hH hY hb hn
      by_cases hiM₁ : i = M + 1
      · subst i
        exact early_decay_interior_first hM hH hY (hHp.sum_pos hHn) (hYp.sum_pos hYe) hb hn
      have hiM₂ : M + 2 ≤ i := by omega
      -- Columns q through M - 1 have the left arm as their last prefix.
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (List.max?_eq_none_iff.not.mpr hYe)
      have hqa := List.max?_eq_some_iff.mp hq
      have hqM : q ≤ M := hY _ hqa.1
      let T : Word := H ++ M :: Y
      have hTB : Bounded M T := bounded_max_split hH hY
      have hTp : PositiveHost T := positive_max_split (by omega) hHp hYp
      have hG (P : Word) (hP : P <+: T) (hneq : P ≠ T) :=
        hL.geometric P (hTp.prefix hP) ((hTp.prefix_sum_lt hP hneq).trans_le hw)
          M hM (hTB.of_prefix hP) b hb
      let old (d : ℕ) := pathCoeff M b (lastPrefix d T) (i - (d + 1))
      let new (d : ℕ) := pathCoeff M b (lastPrefix d T) ((i + 1) - (d + 1))
      have hfirst : new 0 ≤ 0 := by
        obtain ⟨P, hP⟩ := lastPrefix_some_of_max (by omega : 0 < M) H Y
        have hpre := (lastPrefix_proper hP).1
        have hh := filtered_positive_prefix hb.1 hl hδ.2 hγ hTp hG i hpre (List.prefix_refl T)
        change max 0 (pathCoeff M b (some P) i) ≤ max 0 (pathCoeff M b (some T) i) at hh
        change new 0 ≤ _
        unfold new T
        rw [hP, Nat.add_sub_cancel]
        exact (le_max_right _ _).trans (hh.trans_eq (max_eq_left hn))
      have hpos (d : ℕ) (hd : d + 1 < M) : max 0 (new (d + 1)) ≤ max 0 (old d) := by
        obtain ⟨P, hP⟩ := lastPrefix_some_of_max (by omega : d < M) H Y
        obtain ⟨Q, hQ⟩ := lastPrefix_some_of_max hd H Y
        have hnest := lastPrefix_nested (Nat.le_succ d) hP hQ
        have hs := filtered_positive_prefix hb.1 hl hδ.2 hγ hTp hG (i - (d + 1)) hnest
          (lastPrefix_proper hP).1
        unfold old new T
        rw [hP, hQ, show i + 1 - (d + 1 + 1) = i - (d + 1) by omega]
        exact hs
      have htail (d : ℕ) (hqd : q ≤ d) (hdM : d < M) : lastPrefix d T = some H := by
        have hd₀ := (lastPrefix_none_iff d Y).mpr (fun a ha => (hqa.2 a ha).trans hqd)
        simp [T, lastPrefix_split hdM, hd₀]
      have hpersist (d : ℕ) (hd : d < q) (hneg : old d ≤ 0) : new d ≤ old d := by
        obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.mp
          (show lastPrefix d Y ≠ none from fun he =>
            hd.not_ge ((lastPrefix_none_iff d Y).mp he q hqa.1))
        obtain ⟨hpre, hlen⟩ := lastPrefix_proper hP
        have hPW : (H ++ M :: P).sum ≤ X.sum := by
          refine le_trans ?_ hw
          obtain ⟨Z, rfl⟩ := hpre
          simp
        have he : lastPrefix d T = some (H ++ M :: P) := by
          simp [T, lastPrefix_split (hd.trans_le hqM), hP]
        have hneg' : pathCoeff M b (some (H ++ M :: P)) (i - (d + 1)) ≤ 0 := by
          simpa only [old, he] using hneg
        have hred := ih P.length (by omega) (hY.of_prefix hpre) (hYp.prefix hpre) hPW
          (i := i - (d + 1)) (by omega) (by omega) hneg' rfl
        simpa only [new, old, he, show i + 1 - (d + 1) = i - (d + 1) + 1 by omega] using hred
      have halign (d : ℕ) (hd : q ≤ d) (hdM : d + 1 < M) : new (d + 1) = old d := by
        unfold old new
        rw [htail d hd (by omega), htail (d + 1) (by omega) hdM,
          show i + 1 - (d + 1 + 1) = i - (d + 1) by omega]
      have hout (hqm : q < M) : 0 ≤ old (M - 1) := by
        unfold old
        rw [htail (M - 1) (by omega) (by omega), show M - 1 + 1 = M by omega]
        exact (pathCoeff_pos_through_cut hHG (by omega) (by omega)).le
      change pathCoeff M b (some T) (i + 1) ≤ pathCoeff M b (some T) i
      rw [pathCoeff_columns (by omega) hb hTB (by omega),
        pathCoeff_columns (by omega) hb hTB (by omega)]
      exact column_sum_le_of_parts (by omega) hfirst hpos
        (column_neg_sum_of_block hqM hpersist halign hout)

theorem FilterFailure.max_swap {M k : ℕ} {H Y : Word} {b : ℝ}
    (hF : FilterFailure M b (H ++ M :: Y) k) (hH : Bounded M H) (hY : Bounded M Y) :
    FilterFailure M b (Y ++ M :: H) k := by
  refine ⟨hF.rank_ge_two, ?_, ?_⟩
  · simpa only [← pathCoeff_max_swap hH hY b] using hF.nonpos
  · simpa only [← pathCoeff_max_swap hH hY b] using hF.increase

theorem OrdinaryFailure.max_swap {M k : ℕ} {H Y : Word}
    (hF : OrdinaryFailure (H ++ M :: Y) k) (hH : Bounded M H) (hY : Bounded M Y) :
    OrdinaryFailure (Y ++ M :: H) k := by
  refine ⟨hF.rank_ge_two, ?_, ?_⟩
  · simpa only [← profile_max_swap hH hY] using hF.nonincrease
  · simpa only [← profile_max_swap hH hY] using hF.determinant

/-- Either arm of an interior maximum is more than `M` ranks from its cut. -/
theorem filterFailure_cuts {M k : ℕ} (hM : 3 ≤ M) {X H Y : Word}
    (hL : LighterHypotheses X) (hH : Bounded M H) (hY : Bounded M Y)
    (hHp : PositiveHost H) (hYp : PositiveHost Y) (hHn : H ≠ []) (hYn : Y ≠ [])
    (hw : (H ++ M :: Y).sum ≤ X.sum) {b : ℝ} (hb : b ∈ Icc 0 1)
    (hF : FilterFailure M b (H ++ M :: Y) k) :
    M < k - pathCut M b H ∧ M < k - pathCut M b Y := by
  constructor
  · by_contra! h
    exact hF.increase.not_ge (early_decay_max_split hM hL hH hY hHp hYp hHn hw hb
      hF.rank_ge_two (by omega) hF.nonpos)
  · by_contra! h
    have hF' := hF.max_swap hH hY
    have hw' : (Y ++ M :: H).sum ≤ X.sum := by simp at hw ⊢; omega
    exact hF'.increase.not_ge (early_decay_max_split hM hL hY hH hYp hHp hYn hw' hb
      hF'.rank_ge_two (by omega) hF'.nonpos)

end Vatter
