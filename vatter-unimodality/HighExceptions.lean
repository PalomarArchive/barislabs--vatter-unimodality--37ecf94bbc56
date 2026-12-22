module

public import HighSmoothing
public import Mathlib.Tactic.IntervalCases

/-! The two remaining degrees in the larger-ceiling smoothed sign. -/

@[expose] public section


namespace VatterHigh

open PowerSeries Vatter VatterSigns

noncomputable section

private theorem early_at_ceiling {M i : ℕ} {Y : Word} (hY : Bounded M Y)
    (hi : 1 ≤ i) (hiM : i ≤ M) :
    realRatio Y (M - 1) * gainRank M Y (i - 1) ≤ gainRank M Y i := by
  by_cases h : i = 1
  · subst i
    simpa using gainRank_nonneg hY 1
  · have hstep := early_gain_step (M := M) (n := i - 2) (by omega) Y
    rw [show i-2+1=i-1 by omega, show i-2+2=i by omega] at hstep
    exact (mul_le_mul_of_nonneg_right (realRatio_anti Y (show i-2 ≤ M-1 by omega))
      (gainRank_nonneg hY _)).trans hstep

private theorem ceiling_above_witness {M j : ℕ} {Y : Word} (hj : M < j) :
    witnessRate M Y j ≤ realRatio Y (M - 1) :=
  (witnessRate_le_cumulativeRatio hj (by omega) Y).trans (realRatio_anti Y (by omega))

private theorem geomGain_early_bound {M i : ℕ} {b : ℝ} {Y : Word} (hY : Bounded M Y)
    (hi : i ≤ M) (hb : 0 ≤ b) (hsb : b < realRatio Y (M - 1)) :
    let s := realRatio Y (M - 1)
    geomGain M b Y i ≤ s * gainRank M Y i / (s - b) := by
  dsimp only
  let s := realRatio Y (M - 1)
  have hd : 0 < s - b := sub_pos.mpr hsb
  induction i with
  | zero => simp
  | succ i ih =>
      have hstep := early_at_ceiling hY (by omega : 1 ≤ i + 1) hi
      have hstep' : s * gainRank M Y i ≤ gainRank M Y (i + 1) := by
        simpa only [Nat.add_sub_cancel] using hstep
      have hprev : geomGain M b Y i ≤ gainRank M Y (i+1) / (s-b) :=
        (ih (by omega)).trans (div_le_div_of_nonneg_right hstep' hd.le)
      rw [geomGain_succ]
      calc
        _ ≤ gainRank M Y (i+1) + b * (gainRank M Y (i+1) / (s-b)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hprev hb)
        _ = s * gainRank M Y (i+1) / (s-b) := by field_simp [hd.ne']; ring

private theorem ceil_int {n : ℤ} {x : ℝ}
    (hx : ∃ m : ℤ, x = m) (h : (n : ℝ) - 1 < x) : (n : ℝ) ≤ x := by
  obtain ⟨m, rfl⟩ := hx
  have hm : n - 1 < m := by exact_mod_cast h
  exact_mod_cast (show n ≤ m by omega)

private theorem previous_cap {M i : ℕ} {Y : Word} (hY : Bounded M Y)
    (hi : 1 ≤ i) (hiM : i ≤ M) (hs : (73 / 40 : ℝ) ≤ realRatio Y (M - 1))
    {B C : ℤ} (hB : gainRank M Y i ≤ B) (hC : (B : ℝ) < (73 / 40 : ℝ) * ((C : ℝ)+1)) :
    gainRank M Y (i - 1) ≤ C := by
  have h := early_at_ceiling hY hi hiM
  have hp := mul_le_mul_of_nonneg_right hs (gainRank_nonneg hY (i-1))
  obtain ⟨z, hz⟩ := gainRank_integral hY (i-1)
  rw [hz] at h hp ⊢
  have hz' : (z : ℝ) < (C : ℝ) + 1 := by linarith only [h, hp, hB, hC]
  have hz'' : z < C + 1 := by exact_mod_cast hz'
  exact_mod_cast (show z ≤ C by omega)

private theorem geomGain_small {M : ℕ} {b : ℝ} {Y : Word} (hM : 3 ≤ M)
    (hY : Bounded M Y) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hs : (73 / 40 : ℝ) ≤ realRatio Y (M - 1))
    {B C D : ℤ} (hB : gainRank M Y M ≤ B)
    (hC : (B : ℝ) < (73 / 40 : ℝ) * ((C : ℝ) + 1))
    (hD : (C : ℝ) < (73 / 40 : ℝ) * ((D : ℝ) + 1)) (hD' : (D : ℝ) < 73 / 40) :
    geomGain M b Y M ≤ (B : ℝ) + (C : ℝ) * b + (D : ℝ) * b ^ 2 := by
  have hc := previous_cap hY (by omega : 1 ≤ M) le_rfl hs hB hC
  have hd := previous_cap hY (by omega : 1 ≤ M-1) (by omega) hs hc hD
  have he := previous_cap (C := 0) hY (by omega : 1 ≤ M-1-1) (by omega) hs hd
    (by simpa using hD')
  have he' : gainRank M Y (M - 3) = 0 := by
    rw [show M-1-1-1=M-3 by omega] at he
    exact le_antisymm (by exact_mod_cast he) (gainRank_nonneg hY _)
  have hsb : b < realRatio Y (M - 1) := by linarith [hb.2]
  have hzero := geomGain_early_bound hY (i := M-3) (by omega) hb.1 hsb
  dsimp only at hzero
  rw [he', mul_zero, zero_div] at hzero
  have hzero' : geomGain M b Y (M-3) = 0 :=
    le_antisymm hzero (geomGain_nonneg hb.1 hY _)
  have heG : geomGain M b Y M = geomGain M b Y ((M-3)+1+1+1) :=
    congrArg (geomGain M b Y) (by omega)
  rw [heG, geomGain_succ, geomGain_succ, geomGain_succ, hzero']
  rw [show M-3+1+1+1=M by omega, show M-3+1+1=M-1 by omega, show M-3+1=M-1-1 by omega]
  have hc' := mul_le_mul_of_nonneg_left hc hb.1
  have hd' := mul_le_mul_of_nonneg_left hd (sq_nonneg b)
  linarith only [hB, hc', hd']

private theorem smoothed_of_cost {M j cost B C D : ℕ} {b l : ℝ} {Y : Word}
    (hY : Bounded M Y) (hj : 1 ≤ j) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hl₀ : 1 ≤ l) (hl₁ : l ≤ 2)
    (hCost : 0 ≤ upperCost cost B C D b)
    (hQ : geomGain M b Y (j - 1) ≤ (B : ℝ) + (C : ℝ) * b + (D : ℝ) * b ^ 2)
    (hP : (cost : ℝ) ≤ gainRank M Y j) :
    0 ≤ appliedGainCoeff M b (pairedHighRate b l) Y j := by
  obtain ⟨hR₀, hR⟩ := upper_rate hb hl₀ hl₁
  have hbar : 0 ≤ upperHighRate b - b := by linarith
  have hprod := mul_le_mul (sub_le_sub_right hR b) hQ (geomGain_nonneg hb.1 hY (j-1)) hbar
  have htest : 0 ≤ (cost : ℝ) - (upperHighRate b - b) *
      ((B : ℝ) + (C : ℝ) * b + (D : ℝ) * b ^ 2) := hCost
  rw [appliedGain_sub M b _ Y hj]
  linarith only [hP, hprod, htest]

/-- A failed 5/3 step entails 3C + 1 ≤ 5B as well as 73B − 40 ≤ 40C. -/
private theorem first_gain_alternatives {B C : ℤ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : (73 / 40 : ℝ) * (B : ℝ) - 1 ≤ C) :
    (5 / 3 : ℝ) * (B : ℝ) ≤ C ∨ (B = 1 ∧ C = 1) ∨ (B = 2 ∧ C = 3) := by
  by_cases hreg : (5 / 3 : ℝ) * (B : ℝ) ≤ C
  · exact Or.inl hreg
  right
  have hgap : 3 * C < 5 * B := by
    exact_mod_cast (show (3 : ℝ) * C < 5 * B by linarith only [hreg])
  have hfloor : 73 * B - 40 ≤ 40 * C := by
    exact_mod_cast (show (73 : ℝ) * B - 40 ≤ 40 * C by linarith only [h])
  have h4 : B ≤ 4 := by omega
  interval_cases B <;> omega

/-- The degree M+2 test, including the two admissible failures of the earlier ratio. -/
theorem high_smooth_gap_two {M : ℕ} {b : ℝ} {Y : Word}
    (hM : 4 ≤ M) (hY : Bounded M Y) (hYsum : 0 < Y.sum) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hLarge : (73 / 40 : ℝ) ≤ witnessRate M Y (M + 2))
    (hAux : (33 / 40 : ℝ) * (∑ r ∈ Finset.range (M+2), gainRank M Y r) ≤
      gainRank M Y (M+2)) :
    0 ≤ appliedGainCoeff M b (pairedHighRate b (witnessRate M Y (M + 2))) Y (M + 2) := by
  let l := witnessRate M Y (M+2)
  have hl₀ : (1 : ℝ) ≤ l := by linarith
  have hl₁ : l ≤ 2 := (witnessRate_le_cumulativeRatio (by omega) (by omega) Y).trans
    (realRatio_le_two Y _)
  have hs : (73 / 40 : ℝ) ≤ realRatio Y (M-1) :=
    hLarge.trans (ceiling_above_witness (by omega))
  have hs' : (73 / 40 : ℝ) ≤ realRatio Y M :=
    hLarge.trans (by simpa using
      (cumulative_above_witness (Y := Y) (by omega : M < M+2) (le_rfl : M+2 ≤ M+2)))
  have now := larger_gain_at_witness hM hY (by omega : M+2 ≤ M+2) le_rfl hLarge
  obtain ⟨B, hB⟩ := gainRank_integral hY M
  obtain ⟨C, hC⟩ := gainRank_integral hY (M+1)
  have hb₀ := gainRank_nonneg hY M
  have hc₀ := gainRank_nonneg hY (M+1)
  have hP1 := rawGain_first M Y (by omega)
  have hsmall := (sub_le_sub_right (mul_le_mul_of_nonneg_right hs hb₀) 1).trans hP1
  rw [hB, hC] at hsmall
  rw [hB] at hb₀
  rw [hC] at hc₀
  have hRaw := rawGain M Y 0
  simp only [Nat.zero_add, realCum_zero, mul_one] at hRaw
  rw [show (1 : ℕ) = 0 + 1 by rfl, realCum_succ, realCum_zero, profile_one hYsum] at hRaw
  rcases first_gain_alternatives (by exact_mod_cast hb₀) (by exact_mod_cast hc₀) hsmall with
    hreg | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hprev : (5 / 3 : ℝ) * gainRank M Y (M+2-2) ≤ gainRank M Y (M+2-1) := by
      simpa only [Nat.add_sub_cancel, show M+2-1=M+1 by omega, hB, hC] using hreg
    exact high_smooth_two hY hb (by omega) hl₀ hl₁ hAux now hprev
  · have hQ0 := geomGain_small (B := 1) (C := 0) (D := 0) (by omega) hY hb hs
      (by simpa using hB.le) (by norm_num) (by norm_num) (by norm_num)
    have hQ : geomGain M b Y (M+2-1) ≤ (1 : ℝ) + 1 * b + 0 * b ^ 2 := by
      rw [show M+2-1=M+1 by omega, geomGain_succ, hC]
      norm_num at hQ0 ⊢
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ0 hb.1
    have hP2 : (2 : ℝ) ≤ gainRank M Y (M+2) := by
      refine ceil_int (n := 2) (gainRank_integral hY _) ?_
      rw [hC] at hRaw
      norm_num at hRaw ⊢
      linarith only [hRaw, hs']
    exact smoothed_of_cost hY (by omega) hb hl₀ hl₁ (upper_cost_2 b hb.1 hb.2)
      (by exact_mod_cast hQ) (by exact_mod_cast hP2)
  · have hQ0 := geomGain_small (B := 2) (C := 1) (D := 0) (by omega) hY hb hs
      (by simpa using hB.le) (by norm_num) (by norm_num) (by norm_num)
    have hQ : geomGain M b Y (M+2-1) ≤ (3 : ℝ) + 2 * b + b ^ 2 := by
      rw [show M+2-1=M+1 by omega, geomGain_succ, hC]
      have h := mul_le_mul_of_nonneg_left hQ0 hb.1
      norm_num at h ⊢
      linarith only [h]
    have hP6 : (6 : ℝ) ≤ gainRank M Y (M+2) := by
      refine ceil_int (n := 6) (gainRank_integral hY _) ?_
      rw [hC] at hRaw
      norm_num at hRaw ⊢
      linarith only [hRaw, hs']
    exact smoothed_of_cost hY (by omega) hb hl₀ hl₁ (upper_cost_6 b hb.1 hb.2)
      (by push_cast; simpa using hQ) (by exact_mod_cast hP6)

private theorem path_large_endpoint {b s : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hs : (73 / 40 : ℝ) ≤ s) : s - b ≤ 3 * s * (s - pathRate b) := by
  let u : ℝ := 73 / 40
  let t := pathRate b
  have hb₂ : b ^ 2 ≤ b := sq_le hb.1 hb.2
  have hu : u - b ≤ 3 * u * (u - t) := by
    dsimp [u, t, pathRate, path]
    nlinarith only [hb₂, hb.2, hb.1]
  have ht : t ≤ 33 / 20 := (pathRate_mono hb.1 hb.2).trans (by norm_num [pathRate, path])
  have hm : 0 ≤ (s - u) * (3 * (s + u - t) - 1) :=
    mul_nonneg (sub_nonneg.mpr hs) (by dsimp [u]; linarith)
  linarith only [hm, hu]

private theorem high_gap_one_large_input {M : ℕ} {b : ℝ} {Y : Word}
    (hM : 4 ≤ M) (hY : Bounded M Y) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hLarge : (73 / 40 : ℝ) ≤ witnessRate M Y (M+1)) (hB : (6 : ℝ) ≤ gainRank M Y M) :
    0 ≤ appliedGainCoeff M b (pairedHighRate b (witnessRate M Y (M+1))) Y (M+1) := by
  let s := realRatio Y (M-1)
  let t := pathRate b
  let l := witnessRate M Y (M+1)
  let B := gainRank M Y M
  have hs : (73 / 40 : ℝ) ≤ s := hLarge.trans (ceiling_above_witness (by omega))
  have hl₀ : 1 ≤ l := by linarith
  have hl₁ : l ≤ 2 := (ceiling_above_witness (by omega : M < M+1)).trans
    (realRatio_le_two Y _)
  have hls : l ≤ s := ceiling_above_witness (by omega)
  have hsb : b < s := by linarith [hb.2]
  have hd : 0 < s - b := sub_pos.mpr hsb
  have hQ := geomGain_early_bound hY (i := M) le_rfl hb.1 hsb
  obtain ⟨hR₀, _⟩ := upper_rate hb hl₀ hl₁
  have hR : pairedHighRate b l - b ≤ (s + t)/2 - b := by unfold pairedHighRate; linarith
  have hR' : 0 ≤ (s + t)/2 - b := hR₀.trans hR
  have hprod := mul_le_mul hR hQ (geomGain_nonneg hb.1 hY M) hR'
  have hfac : (1 / 6 : ℝ) ≤ s * (s - t) / (2 * (s - b)) := by
    apply (le_div_iff₀ (show 0 < 2 * (s - b) by positivity)).mpr
    linarith only [path_large_endpoint hb hs]
  have hpp := mul_le_mul_of_nonneg_right hfac (gainRank_nonneg hY M)
  have hcore : 1 ≤ s * (s - t) / (2 * (s - b)) * B := by linarith only [hpp, hB]
  have hraw := rawGain_first M Y (by omega)
  have he : s * B - ((s+t)/2-b) * (s * B / (s-b)) = s * (s-t) / (2*(s-b)) * B := by
    field_simp [hd.ne']
    ring
  rw [appliedGain_sub M b _ Y (by omega), Nat.add_sub_cancel]
  linarith only [hprod, hraw, hcore, he]

private theorem high_gap_one_cost {M N B C D : ℕ} {b : ℝ} {Y : Word}
    (hM : 4 ≤ M) (hY : Bounded M Y) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hLarge : (73 / 40 : ℝ) ≤ witnessRate M Y (M+1))
    (hB : gainRank M Y M = (B : ℝ))
    (hC : (B : ℝ) < (73 / 40 : ℝ) * ((C : ℝ) + 1))
    (hD : (C : ℝ) < (73 / 40 : ℝ) * ((D : ℝ) + 1))
    (hD' : (D : ℝ) < 73 / 40) (hN : (N : ℝ) - 1 < (73 / 40 : ℝ) * (B : ℝ) - 1)
    (hCost : 0 ≤ upperCost N B C D b) :
    0 ≤ appliedGainCoeff M b (pairedHighRate b (witnessRate M Y (M+1))) Y (M+1) := by
  let l := witnessRate M Y (M+1)
  have hs : (73 / 40 : ℝ) ≤ realRatio Y (M-1) :=
    hLarge.trans (ceiling_above_witness (by omega))
  have hl₀ : 1 ≤ l := by linarith
  have hl₁ : l ≤ 2 := (ceiling_above_witness (by omega : M < M+1)).trans
    (realRatio_le_two Y _)
  have hQ := geomGain_small (B := (B : ℤ)) (C := (C : ℤ)) (D := (D : ℤ)) (by omega) hY hb hs
    (by simpa using hB.le) (by simpa using hC) (by simpa using hD) (by simpa using hD')
  have hP : (N : ℝ) ≤ gainRank M Y (M+1) := by
    apply ceil_int (n := (N : ℤ)) (gainRank_integral hY _)
    push_cast
    have hRaw := rawGain_first M Y (by omega)
    have hh := mul_le_mul_of_nonneg_right hs (gainRank_nonneg hY M)
    rw [hB] at hRaw hh
    linarith only [hRaw, hh, hN]
  exact smoothed_of_cost hY (by omega) hb hl₀ hl₁ hCost
    (by simpa only [Nat.add_sub_cancel, Int.cast_natCast] using hQ) hP

/-- The degree M+1 test with its precise possible exceptional pair. -/
theorem high_smooth_gap_one {M : ℕ} {b : ℝ} {Y : Word}
    (hM : 4 ≤ M) (hY : Bounded M Y) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hLarge : (73 / 40 : ℝ) ≤ witnessRate M Y (M + 1)) :
    0 ≤ appliedGainCoeff M b (pairedHighRate b (witnessRate M Y (M + 1))) Y (M + 1) ∨
      (gainRank M Y M = 1 ∧ gainRank M Y (M+1) = 1) := by
  let l := witnessRate M Y (M+1)
  have hs : (73 / 40 : ℝ) ≤ realRatio Y (M-1) :=
    hLarge.trans (ceiling_above_witness (by omega))
  have hl₀ : 1 ≤ l := by linarith
  have hl₁ : l ≤ 2 := (ceiling_above_witness (by omega : M < M+1)).trans
    (realRatio_le_two Y _)
  by_cases h6 : (6 : ℝ) ≤ gainRank M Y M
  · exact Or.inl (high_gap_one_large_input hM hY hb hLarge h6)
  obtain ⟨B, hB⟩ := gainRank_integral hY M
  have hBp : (0 : ℝ) ≤ B := hB ▸ gainRank_nonneg hY M
  have hB₀ : (0 : ℤ) ≤ B := by exact_mod_cast hBp
  have hB₅ : B ≤ 5 := by
    rw [hB] at h6
    have hh : B < 6 := by exact_mod_cast lt_of_not_ge h6
    omega
  interval_cases B
  · left
    have hsb : b < realRatio Y (M-1) := by linarith [hb.2]
    have hq := geomGain_early_bound hY (i := M) le_rfl hb.1 hsb
    have hp : gainRank M Y M = 0 := by simpa using hB
    dsimp only at hq
    rw [hp, mul_zero, zero_div] at hq
    rw [appliedGain_sub M b _ Y (by omega), Nat.add_sub_cancel,
      le_antisymm hq (geomGain_nonneg hb.1 hY _), mul_zero, sub_zero]
    exact gainRank_nonneg hY _
  · have hB1 : gainRank M Y M = 1 := by simpa using hB
    by_cases h1 : gainRank M Y (M+1) = 1
    · exact Or.inr ⟨hB1, h1⟩
    · left
      obtain ⟨C, hC⟩ := gainRank_integral hY (M+1)
      have hraw := rawGain_first M Y (by omega)
      rw [hB1, mul_one, hC] at hraw
      have hpos : (0 : ℝ) < C := by linarith only [hraw, hs]
      have hC₀ : (0 : ℤ) < C := by exact_mod_cast hpos
      have hn : C ≠ 1 := by intro he; simp [he] at hC; exact h1 hC
      have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast (show 2 ≤ C by omega)
      have hQ := geomGain_small (B := 1) (C := 0) (D := 0) (by omega) hY hb hs
        (by simpa using hB.le) (by norm_num) (by norm_num) (by norm_num)
      refine smoothed_of_cost hY (by omega) hb hl₀ hl₁ (upper_cost_2 b hb.1 hb.2) ?_ ?_
      · rw [Nat.add_sub_cancel]
        norm_num at hQ ⊢
        linarith only [hQ, hb.1]
      · simpa [hC] using hC2
  · exact Or.inl (high_gap_one_cost hM hY hb hLarge (by simpa using hB)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (upper_cost_3 b hb.1 hb.2))
  · exact Or.inl (high_gap_one_cost hM hY hb hLarge (by simpa using hB)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (upper_cost_5 b hb.1 hb.2))
  · exact Or.inl (high_gap_one_cost hM hY hb hLarge (by simpa using hB)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (upper_cost_7 b hb.1 hb.2))
  · exact Or.inl (high_gap_one_cost hM hY hb hLarge (by simpa using hB)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (upper_cost_9 b hb.1 hb.2))

end

end VatterHigh

#print axioms VatterHigh.high_smooth_gap_two

#print axioms VatterHigh.high_smooth_gap_one

