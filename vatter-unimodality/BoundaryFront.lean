module

public import BoundaryHostRows

/-! The two front estimates in Section 6.4. -/

@[expose] public section


namespace VatterBoundaryArm

open PowerSeries Set Vatter VatterSigns VatterHigh

noncomputable section

/-- Early gains have the ordinary cumulative ratio at the ceiling as a lower ratio. -/
theorem early_gain_ceiling_mul {M i : ℕ} {Y : Word} (hY : Bounded M Y)
    (hi : 1 ≤ i) (hM : i ≤ M) :
    realRatio Y (M-1) * gainRank M Y (i-1) ≤ gainRank M Y i := by
  by_cases h : i = 1
  · subst i
    simpa using gainRank_nonneg hY 1
  · have hs := early_gain_step (M := M) (n := i-2) (by omega) Y
    rw [show i-2+1=i-1 by omega, show i-2+2=i by omega] at hs
    exact (mul_le_mul_of_nonneg_right (realRatio_anti Y (by omega : i-2≤M-1))
      (gainRank_nonneg hY _)).trans hs

/-- Up to the ceiling the gain subtracts only the current rank. -/
private theorem early_gain_sub {M i : ℕ} (hi : 0 < i) (hiM : i ≤ M) (Y : Word) :
    gainRank M Y i = realCum Y (i-1) - profile (some Y) i := by
  rw [gainRank, early_gain_formula hi hiM, sub_mul, realRatio_mul, realCum_succ,
    show i-1+1=i by omega]
  ring

/-- A full unit of slack makes all ordinary tilted gains through the boundary nonnegative. -/
theorem front_large_slack {M : ℕ} {Y : Word} {b R : ℝ} (hM : 3 ≤ M) (hY : Bounded M Y)
    (hb : 0 ≤ b) (hR : R ≤ realRatio Y (M-1))
    (hg : 1 ≤ realRatio Y (M-1) * profile (some Y) M - profile (some Y) (M+1)) :
    0 ≤ appliedGainCoeff M b R Y (M+1) := by
  have hlast : realRatio Y (M-1) * gainRank M Y M ≤ gainRank M Y (M+1) := by
    rw [early_gain_sub (by omega) le_rfl, last_gain_formula, mul_sub, realRatio_mul,
      show M-1+1=M by omega]
    linarith only [hg]
  rw [appliedGainCoeff, smoothFactor, mul_assoc, mul_left_comm, coeff_mul_range]
  apply Finset.sum_nonneg
  intro i _
  rw [coeff_geomSeries]
  refine mul_nonneg (pow_nonneg hb i) ?_
  generalize hk : M + 1 - i = k
  cases k with
  | zero => simp
  | succ k =>
      rw [coeff_tilt_succ, sub_nonneg]
      refine (mul_le_mul_of_nonneg_right hR (gainRank_nonneg hY k)).trans ?_
      by_cases he : k = M
      · subst k
        exact hlast
      · simpa only [Nat.add_sub_cancel] using
          early_gain_ceiling_mul hY (by omega : 1 ≤ k+1) (by omega)

/-- The geometric sum at the ceiling has just the three displayed front terms. -/
theorem geomGain_front {M : ℕ} {Y : Word} {b : ℝ} (hM : 3 ≤ M) (hM' : M≤5)
    (h2 : profile (some Y) 2 = 2) (hYn : 0 < Y.sum) :
    geomGain M b Y M = gainRank M Y M + b*gainRank M Y (M-1) + b^2*gainRank M Y (M-2) := by
  have h1 : gainRank M Y 1 = 0 := by
    rw [early_gain_sub (by omega) (by omega), profile_one hYn]
    norm_num
  have h2' : gainRank M Y 2 = 0 := by
    rw [early_gain_sub (by omega) (by omega), h2, show (2:ℕ)-1=0+1 by rfl,
      realCum_succ, profile_one hYn, realCum_zero]
    norm_num
  rw [geomGain, coeff_mul_range]
  unfold gainRank at h1 h2' ⊢
  interval_cases M <;> norm_num [Finset.sum_range_succ, h1, h2']

theorem rowGain_actual {M i : ℕ} (hM : 3 ≤ M) (hM' : M≤5)
    (hi : 1≤i) (hi' : i≤M+1) (Y : Word) :
    (rowGain M (boundaryRanks M Y) i : ℝ) = gainRank M Y i := by
  rw [← boundary_profileGain hM hM' hi hi' Y]
  simp [rowGain, profileGain, Function.comp_def]

private theorem smoothed_front {M : ℕ} {Y : Word} {b R : ℝ} (hM : 3 ≤ M) (hM' : M≤5)
    (h2 : profile (some Y) 2 = 2) (hYn : 0 < Y.sum) :
    appliedGainCoeff M b R Y (M+1) = gainRank M Y (M+1) -
      (R-b)*(gainRank M Y M + b*gainRank M Y (M-1) + b^2*gainRank M Y (M-2)) := by
  rw [appliedGain_sub M b R Y (by omega), Nat.add_sub_cancel, geomGain_front hM hM' h2 hYn]

private theorem mul_le_pos_part {x b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) : x*b ≤ max 0 x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
    exact mul_le_of_le_one_right hx hb.2
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hb.1).trans (le_max_left 0 x)

/-- The paired front bound follows by bounding the positive coefficients at one. -/
theorem front_paired_row {M : ℕ} {Y : Word} {b R : ℝ} (hM : 3 ≤ M) (hM' : M≤5)
    (hY : Bounded M Y) (h2 : profile (some Y) 2 = 2) (hYn : 0 < Y.sum)
    (hb : b ∈ Icc (0:ℝ) 1) (hr : 4 ≤ M → R ≤ pairedArmRate b (1/2) (realRatio Y M))
    (hrow : pairedRow M (boundaryRanks M Y)) :
    0 ≤ appliedGainCoeff M b R Y (M+1) ∨
      (gainRank M Y M = 1 ∧ gainRank M Y (M+1) = 1) := by
  let B := gainRank M Y M
  let W := gainRank M Y (M-1)
  let V := gainRank M Y (M-2)
  let C := gainRank M Y (M+1)
  let p := boundaryRanks M Y
  let r := ((1:ℝ)+realRatio Y M)/2
  let d : ℝ := 27/40
  have hnB : 0 ≤ B := gainRank_nonneg hY _
  have hnW : 0 ≤ W := gainRank_nonneg hY _
  have hnV : 0 ≤ V := gainRank_nonneg hY _
  have hB : (rowGain M p M : ℝ) = B := rowGain_actual hM hM' (by omega) (by omega) Y
  have hW : (rowGain M p (M-1) : ℝ) = W := rowGain_actual hM hM' (by omega) (by omega) Y
  have hV : (rowGain M p (M-2) : ℝ) = V := rowGain_actual hM hM' (by omega) (by omega) Y
  have hC : (rowGain M p (M+1) : ℝ) = C := rowGain_actual hM hM' (by omega) le_rfl Y
  rcases hrow with ⟨h1,h2'⟩ | ⟨h4,hh⟩
  · right
    change rowGain M p M = 1 at h1
    change rowGain M p (M+1) = 1 at h2'
    rw [h1, Rat.cast_one] at hB
    rw [h2', Rat.cast_one] at hC
    exact ⟨hB.symm,hC.symm⟩
  · left
    have hs : r*B + max 0 (r*W-d*B) + max 0 (r*V-d*W) ≤ C := by
      have he := Rat.cast_le (K := ℝ).mpr hh
      push_cast at he
      rw [hB, hW, hV, hC, boundary_prefixRate hM hM'] at he
      exact he
    have hR : R-b ≤ r-d*b := by
      have he := hr h4
      unfold pairedArmRate pathRate at he
      change R-b ≤ (1+realRatio Y M)/2 - (27:ℝ)/40*b
      linarith only [he, path_le_linear hb]
    have hq : 0 ≤ B+b*W+b^2*V :=
      add_nonneg (add_nonneg hnB (mul_nonneg hb.1 hnW)) (mul_nonneg (sq_nonneg b) hnV)
    rw [smoothed_front hM hM' h2 hYn]
    apply sub_nonneg.mpr
    have hb₂ : b^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg b,pow_le_one₀ hb.1 hb.2⟩
    have hl := mul_le_pos_part (x := r*W-d*B) hb
    have hh := mul_le_pos_part (x := r*V-d*W) hb₂
    have hneg : 0 ≤ d*V*b^3 := mul_nonneg (mul_nonneg (by norm_num [d]) hnV) (pow_nonneg hb.1 _)
    calc
      (R-b)*(B+b*W+b^2*V) ≤ (r-d*b)*(B+b*W+b^2*V) :=
        mul_le_mul_of_nonneg_right hR hq
      _ = r*B + (r*W-d*B)*b + (r*V-d*W)*b^2 - d*V*b^3 := by ring
      _ ≤ C := by linarith only [hs, hl, hh, hneg]

/-- The largest boundary window is bounded above by the witness. -/
theorem largestWindow_le_witness {M : ℕ} {Y : Word} (hM : 3 ≤ M) (hM' : M≤5) :
    (largestWindow M (boundaryRanks M Y) : ℝ) ≤ witnessRate M Y (M+1) := by
  let f := fun i => windowRate (boundaryRanks M Y) (M+1) (i+1)
  let l := witnessRate M Y (M+1)
  have hfold (is : List ℕ) (u : ℚ) (hu : (u:ℝ)≤l)
      (hi : ∀ i ∈ is, (f i : ℝ) ≤ l) :
      ((is.foldl (fun q i => max q (f i)) u : ℚ) : ℝ) ≤ l := by
    induction is generalizing u with
    | nil => exact hu
    | cons i is ih =>
        rw [List.foldl_cons]
        apply ih
        · rw [Rat.cast_max]
          exact max_le hu (hi i List.mem_cons_self)
        · exact fun k hk => hi k (List.mem_cons_of_mem _ hk)
  apply hfold (List.range M) 0
  · simpa only [Rat.cast_zero] using witnessRate_nonneg M Y (M+1)
  · intro i hi
    have hi' := List.mem_range.mp hi
    change (windowRate (boundaryRanks M Y) (M+1) (i+1) : ℝ) ≤ l
    rw [boundary_windowRate hM hM' (by omega) (by omega)]
    exact witnessWindowRatio_le_witnessRate Y (by omega) (by omega)

/-- The single front cost decreases from the certified lower endpoint. -/
theorem front_single_row {M : ℕ} {Y : Word} {b R : ℝ} (hM : 3 ≤ M) (hM' : M≤5)
    (hY : Bounded M Y) (h2 : profile (some Y) 2 = 2) (hYn : 0 < Y.sum)
    (hb : b ∈ Icc 0 (boundaryTop M : ℝ))
    (hl : (boundaryLower M (boundaryRanks M Y) : ℝ) ≤ b)
    (hR : R ≤ (largestWindow M (boundaryRanks M Y) : ℝ))
    (hrow : singleRow M (boundaryRanks M Y)) :
    0 ≤ appliedGainCoeff M b R Y (M+1) := by
  let B := gainRank M Y M
  let W := gainRank M Y (M-1)
  let V := gainRank M Y (M-2)
  let C := gainRank M Y (M+1)
  let p := boundaryRanks M Y
  let r : ℝ := largestWindow M p
  let lo : ℝ := boundaryLower M p
  have hB : (rowGain M p M : ℝ) = B := rowGain_actual hM hM' (by omega) (by omega) Y
  have hW : (rowGain M p (M-1) : ℝ) = W := rowGain_actual hM hM' (by omega) (by omega) Y
  have hV : (rowGain M p (M-2) : ℝ) = V := rowGain_actual hM hM' (by omega) (by omega) Y
  have hC : (rowGain M p (M+1) : ℝ) = C := rowGain_actual hM hM' (by omega) le_rfl Y
  have htop : boundaryLower M p ≤ boundaryTop M :=
    Rat.cast_le.mp (show lo ≤ (boundaryTop M : ℝ) from hl.trans hb.2)
  have hs : (r-lo)*(B+lo*W+lo^2*V) ≤ C := by
    have he := Rat.cast_le (K := ℝ).mpr (hrow htop)
    unfold rowCost at he
    push_cast at he
    rw [hB, hW, hV, hC] at he
    exact he
  have hs' : r ≤ realRatio Y (M-1) :=
    (largestWindow_le_witness hM hM').trans <|
      (witnessRate_le_cumulativeRatio (by omega : M<M+1) (by omega) Y).trans
        (by simpa only [Nat.add_sub_cancel] using realRatio_anti Y (show M-1≤M by omega))
  have hq : 0 ≤ B+b*W+b^2*V :=
    add_nonneg (add_nonneg (gainRank_nonneg hY _) (mul_nonneg hb.1 (gainRank_nonneg hY _)))
      (mul_nonneg (sq_nonneg b) (gainRank_nonneg hY _))
  have h1 : r*W-B ≤ 0 := sub_nonpos.mpr <|
    (mul_le_mul_of_nonneg_right hs' (gainRank_nonneg hY (M-1))).trans
      (early_gain_ceiling_mul hY (by omega : 1≤M) le_rfl)
  have h2' : r*V-W ≤ 0 := by
    have he := early_gain_ceiling_mul hY (i := M-1) (by omega) (by omega)
    rw [show M-1-1=M-2 by omega] at he
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_right hs' (gainRank_nonneg hY (M-2))).trans he)
  have hlo : 0 ≤ lo := by
    unfold lo boundaryLower
    rw [Rat.cast_max, Rat.cast_zero]
    exact le_max_left _ _
  have hbl : lo ≤ b := hl
  have hL1 := mul_le_mul_of_nonpos_left hbl h1
  have hL2 := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hlo hbl 2) h2'
  have hL3 := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hlo hbl 3)
    (neg_nonpos.mpr (gainRank_nonneg hY (M-2)))
  rw [smoothed_front hM hM' h2 hYn]
  apply sub_nonneg.mpr
  calc
    (R-b)*(B+b*W+b^2*V) ≤ (r-b)*(B+b*W+b^2*V) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hR b) hq
    _ = r*B + (r*W-B)*b + (r*V-W)*b^2 + (-V)*b^3 := by ring
    _ ≤ r*B + (r*W-B)*lo + (r*V-W)*lo^2 + (-V)*lo^3 := by
      change (-V)*b^3 ≤ (-V)*lo^3 at hL3
      linarith only [hL1, hL2, hL3]
    _ = (r-lo)*(B+lo*W+lo^2*V) := by ring
    _ ≤ C := hs

end

end VatterBoundaryArm

#print axioms VatterBoundaryArm.front_large_slack
#print axioms VatterBoundaryArm.geomGain_front
#print axioms VatterBoundaryArm.front_paired_row

#print axioms VatterBoundaryArm.front_single_row

