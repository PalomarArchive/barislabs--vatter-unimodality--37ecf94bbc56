module

public import LowWitness

/-! Small rectangle witness rates pay the smoothed right gain through the cut. -/

@[expose] public section


namespace Vatter

open Set PowerSeries
noncomputable section

theorem appliedGainCoeff_nonneg_of_rate_le_pole {M i : ℕ} {b l : ℝ} (hb : 0 ≤ b) (hl : l ≤ b)
    {Y : Word} (hY : Bounded M Y) : 0 ≤ appliedGainCoeff M b l Y i := by
  rw [appliedGainCoeff, coeff_mul_range]
  apply Finset.sum_nonneg
  intro j _
  refine mul_nonneg ?_ (gain_coeff_nonneg hY _)
  cases j with
  | zero => simp
  | succ j =>
      rw [coeff_smooth_succ]
      exact mul_nonneg (sub_nonneg.mpr hl) (pow_nonneg hb j)

/-- Pass to the endpoint of a strictly increasing interval of checked comparison rates. -/
theorem appliedGainCoeff_nonneg_of_lt_rates {M i : ℕ} {b a l : ℝ} (hb : 0 ≤ b) (hal : a < l)
    {Y : Word} (hY : Bounded M Y)
    (hrates : ∀ r ∈ Ioo a l, 0 ≤ appliedGainCoeff M b r Y i) :
    0 ≤ appliedGainCoeff M b l Y i := by
  cases i with
  | zero => simp
  | succ n =>
      let P := coeff (n + 1) (geomSeries b * gain M Y)
      let Q := coeff n (geomSeries b * gain M Y)
      rw [appliedGainCoeff_succ, sub_nonneg]
      change l * Q ≤ P
      obtain hp | hzero := (geom_gain_coeff_nonneg hb hY n).lt_or_eq
      · by_contra! hbad
        have hsmall : P / Q < l := (div_lt_iff₀ hp).mpr hbad
        obtain ⟨r, hr, hrl⟩ := exists_between (max_lt hal hsmall)
        have hs := hrates r ⟨(le_max_left _ _).trans_lt hr, hrl⟩
        rw [appliedGainCoeff_succ, sub_nonneg] at hs
        exact ((div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hr)).not_ge hs
      · change 0 = Q at hzero
        rw [← hzero, mul_zero]
        exact geom_gain_coeff_nonneg hb hY _

theorem appliedGainCoeff_rank_one_zero {M : ℕ} {Y : Word}
    (hY : Bounded M Y) (hY₁ : 0 < Y.sum) (b l γ : ℝ) : appliedGainCoeff M b l Y 1 = 0 := by
  rw [appliedGainCoeff_eq_filtered_diff b l γ hY, filteredCoeff_one, filteredCoeff_one,
    profile_zero, profile_zero, profile_one hY₁,
    profile_one (by simpa only [List.sum_append, List.sum_singleton] using
      Nat.add_pos_left hY₁ M), sub_self]

/-- Positivity on the arm or its append gives a nonnegative smoothed gain at this rank. -/
theorem appliedGainCoeff_nonneg_of_prefix_positive {M i : ℕ} {b l γ : ℝ}
    (hb : 0 ≤ b) (hbl : b ≤ l) (hδ : l - b ≤ 1) (hγ : 0 ≤ γ) {Y : Word}
    (hY : Bounded M Y) (hPos : PositiveHost (Y ++ [M]))
    (hG : ∀ P : Word, P <+: Y ++ [M] → P ≠ Y ++ [M] → SmoothedOrder b l γ (some P))
    (h : 0 < filteredCoeff b l γ (some Y) i ∨ 0 < filteredCoeff b l γ (some (Y ++ [M])) i) :
    0 ≤ appliedGainCoeff M b l Y i := by
  have hs := filtered_positive_prefix hb hbl hδ hγ hPos hG i (List.prefix_append Y [M])
    (List.prefix_refl _)
  have hnew : 0 < filteredCoeff b l γ (some (Y ++ [M])) i := by
    obtain h | h := h
    · exact (lt_max_iff.mp ((h.trans_le (le_max_right 0 _)).trans_le hs)).resolve_left
        (lt_irrefl _)
    · exact h
  rw [max_eq_right hnew.le] at hs
  rw [appliedGainCoeff_eq_filtered_diff b l γ hY, sub_nonneg]
  exact (le_max_right _ _).trans hs

/-- The small-rate gain sign at the actual rectangle rate, including equality at the endpoints. -/
theorem low_appliedGain_nonneg {M p v i : ℕ} (hM : 3 ≤ M) (hp : 1 ≤ p) (hv : M < v)
    (hi : i ≤ v) {b : ℝ} (hb : b ∈ Icc 0 1) {X Y : Word} (hL : LighterHypotheses X)
    (hYp : PositiveHost Y) (hY : Bounded M Y) (hY₁ : 0 < Y.sum) (hw : (Y ++ [M]).sum < X.sum)
    (hl : rectangleRate M b p Y v ≤ pathRate b) :
    0 ≤ appliedGainCoeff M b (rectangleRate M b p Y v) Y i := by
  by_cases hbRate : rectangleRate M b p Y v ≤ b
  · exact appliedGainCoeff_nonneg_of_rate_le_pole hb.1 hbRate hY
  apply appliedGainCoeff_nonneg_of_lt_rates hb.1 (lt_of_not_ge hbRate) hY
  intro l hrates
  obtain rfl | rfl | hi₂ : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
  · simp
  · rw [appliedGainCoeff_rank_one_zero hY hY₁ b l (pathCorrection M b)]
  have hbl := hrates.1.le
  have hlpath := hrates.2.le.trans hl
  have hPos : PositiveHost (Y ++ [M]) :=
    positive_max_split (by omega) hYp (by simp [PositiveHost])
  have hBound := bounded_snoc_max hY
  have post (T : Word) (hT : T <+: Y ++ [M]) :
      SmoothedPost b l (pathCorrection M b) (some T) := by
    have hwT : T.sum < X.sum := by
      have hh : T.sum ≤ (Y ++ [M]).sum := by
        obtain ⟨S, hS⟩ := hT
        rw [← hS, List.sum_append]
        omega
      exact hh.trans_lt hw
    exact fixedPole_smoothedPost hM hb hbl hlpath (hL.ordinary T (hPos.prefix hT) hwT)
      (fun z hz => hL.geometric T (hPos.prefix hT) hwT M hM (hBound.of_prefix hT) z hz)
  have hpostY := post Y (List.prefix_append _ _)
  have hpostM := post (Y ++ [M]) (List.prefix_refl _)
  have hGY := smoothedOrder_of_post hb.1 hpostY
  have hGM := smoothedOrder_of_post hb.1 hpostM
  have hδ := (sub_le_sub_right hlpath b).trans (pathDelta_bounds hb).2
  have hfirst := filtered_first_at_lower_rate hM hb hlpath hY₁
  have hpos := rectangle_witness_positive hM hp hv hb hbl hrates.2 hY hGY hpostY hpostM hfirst
  apply appliedGainCoeff_nonneg_of_prefix_positive (γ := pathCorrection M b) hb.1 hbl hδ
    (pathCorrection_nonneg (by omega) hb) hY hPos
  · exact fun P hp _ => smoothedOrder_of_post hb.1 (post P hp)
  · exact hpos.elim (fun ht => Or.inl (filteredCoeff_pos_before hGY hi₂ hi ht))
      (fun ht => Or.inr (filteredCoeff_pos_before hGM hi₂ hi ht))

/-- At a small witness rate the tilted coefficient cannot be a positive failure witness. -/
theorem low_rectangle_nonpos {M v : ℕ} (hM : 3 ≤ M) (hv : M < v) {b : ℝ}
    (hb : b ∈ Icc 0 1) {X H Y : Word} (hL : LighterHypotheses X)
    (hHp : PositiveHost H) (hYp : PositiveHost Y) (hH : Bounded M H) (hY : Bounded M Y)
    (hH₁ : 0 < H.sum) (hY₁ : 0 < Y.sum) (hw : (H ++ M :: Y).sum ≤ X.sum)
    (hl : rectangleRate M b (pathCut M b H) Y v ≤ pathRate b) :
    let p := pathCut M b H
    let l := rectangleRate M b p Y v
    coeff (p + v + 1) (tiltFactor l * filteredSeries b (pathRate b) (pathCorrection M b)
      (some (H ++ M :: Y))) ≤ 0 := by
  let p := pathCut M b H
  let l := rectangleRate M b p Y v
  have hp : 1 ≤ p := one_le_pathCut M b H
  have hwH : H.sum < X.sum := by simp at hw; omega
  have hwHM : (H ++ [M]).sum ≤ X.sum := by simp at hw ⊢; omega
  have hwYM : (Y ++ [M]).sum < X.sum := by simp at hw ⊢; omega
  have hG (u : ℝ) (hu : u ∈ Icc 0 1) := hL.geometric H hHp hwH M hM hH u hu
  have hpost := path_smoothedPost (by omega : 2 ≤ M) hG hb
  have hn : H ≠ [] := by rintro rfl; simp at hH₁
  have hgain (i : ℕ) (hi : i ≤ p) : 0 ≤ pathGainCoeff M b H i :=
    pathGainCoeff_nonneg_through_cut hM hb hL hHp hn hH hwHM hi
  have hrect := path_rectangle_upper hM hv hb hH hY hH₁ (hG b hb) hgain
    (show rectangleRate M b p Y v ≤ l from le_rfl)
  refine hrect.trans (neg_nonpos.mpr (Finset.sum_nonneg ?_))
  intro j hj
  have hjv : j ≤ v := by have := Finset.mem_range.mp hj; omega
  exact mul_nonneg (pathCharge_nonneg hM hb hpost _)
    (low_appliedGain_nonneg hM hp hv hjv hb hL hYp hY hY₁ hwYM hl)

theorem low_excludes_geometric_failure {M v k : ℕ} (hM : 3 ≤ M) (hv : M < v) {b : ℝ}
    (hb : b ∈ Icc 0 1) {X H Y : Word} (hL : LighterHypotheses X)
    (hHp : PositiveHost H) (hYp : PositiveHost Y) (hH : Bounded M H) (hY : Bounded M Y)
    (hH₁ : 0 < H.sum) (hY₁ : 0 < Y.sum) (hw : (H ++ M :: Y).sum ≤ X.sum)
    (hk : pathCut M b H + v = k) (hl : rectangleRate M b (pathCut M b H) Y v ≤ pathRate b)
    (hneg : pathCoeff M b (some (H ++ M :: Y)) k ≤ 0)
    (hpos : 0 < pathCoeff M b (some (H ++ M :: Y)) (k + 1)) : False := by
  have hn := low_rectangle_nonpos hM hv hb hL hHp hYp hH hY hH₁ hY₁ hw hl
  dsimp only at hn
  rw [hk] at hn
  exact (geometric_failure_tilt_pos (rectangleRate_nonneg M b _ Y v) hneg hpos).not_ge hn

/-- The only small-rate ordinary case left for the changed cuts has `λ < ρ < 1`. -/
theorem low_ordinary_rate_lt_ratio {M v k : ℕ} (hM : 3 ≤ M) (hv : M < v) {X H Y : Word}
    (hL : LighterHypotheses X) (hHp : PositiveHost H) (hYp : PositiveHost Y)
    (hH : Bounded M H) (hY : Bounded M Y) (hH₁ : 0 < H.sum) (hY₁ : 0 < Y.sum)
    (hw : (H ++ M :: Y).sum ≤ X.sum) (hk : pathCut M 0 H + v = k)
    (hl : rectangleRate M 0 (pathCut M 0 H) Y v ≤ 1) (hF : OrdinaryFailure (H ++ M :: Y) k) :
    rectangleRate M 0 (pathCut M 0 H) Y v < ordinaryRatio (H ++ M :: Y) k ∧
      ordinaryRatio (H ++ M :: Y) k < 1 := by
  have hn := low_rectangle_nonpos hM hv ⟨le_rfl, zero_le_one⟩ hL hHp hYp hH hY hH₁ hY₁ hw
    (by simpa only [pathRate_zero] using hl)
  dsimp only at hn
  rw [hk] at hn
  constructor
  · exact lt_of_not_ge (fun h => (hF.tilt_pos (M := M) (Or.inl h)).not_ge hn)
  · apply lt_of_le_of_ne hF.ratio_bounds.2
    intro h
    exact (hF.tilt_pos (M := M) (Or.inr ⟨h, rectangleRate_nonneg M 0 _ Y v⟩)).not_ge hn

end

end Vatter
