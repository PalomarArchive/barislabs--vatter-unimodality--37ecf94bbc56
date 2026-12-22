module

public import TernaryGaps
public import AppliedGain

/-! The initial coefficients of the ternary gain product. -/

@[expose] public section


namespace VatterTernary

open PowerSeries Vatter VatterExpansion VatterHigh

noncomputable section

private theorem fits_eq_of_sum_eq {A H : Word} (hf : Fits A H)
    (hH : PositiveHost H) (he : A.sum = H.sum) : A = H := by
  induction hf with
  | nil H =>
      cases H with
      | nil => rfl
      | cons a H =>
          have ha := hH a (by simp)
          simp only [List.sum_cons, List.sum_nil] at he
          omega
  | skip a hf ih =>
      have ha := hH a (by simp)
      have hh := hf.sum_le
      simp only [List.sum_cons] at he
      omega
  | @take d a A H hd hda hf ih =>
      have hh := hf.sum_le
      simp only [List.sum_cons] at he
      have hd' : d = a := by omega
      have ht : A.sum = H.sum := by omega
      rw [hd', ih (fun b hb => hH b (by simp [hb])) ht]

private theorem profile_at_sum {H : Word} (hH : PositiveHost H) :
    profile (some H) H.sum = 1 := by
  obtain ⟨A, hf, he⟩ := exists_fit_sum H H.sum le_rfl
  have ht := fits_eq_of_sum_eq hf hH he
  subst A
  have hs : wordsOfWeight H H.sum = {H} := by
    ext W
    simp only [mem_wordsOfWeight, Finset.mem_singleton]
    constructor
    · rintro ⟨hfit, hs⟩
      exact fits_eq_of_sum_eq hfit hH hs
    · rintro rfl
      exact ⟨hf, rfl⟩
  simp [profile_eq_card, hs]

private theorem profile3_pos {H : Word} (hH : IsBinary H) (h2 : profile (some H) 2 = 2) :
    0 < profile (some H) 3 := by
  have hh : 0 < profile (some H) 2 := by rw [h2]; norm_num
  have hsum := (profile_pos_iff H 2).mp hh
  have hne : H.sum ≠ 2 := by
    intro he
    have hx := profile_at_sum (H := H) (fun a ha => by rcases hH a ha with rfl | rfl <;> decide)
    rw [he, h2] at hx
    norm_num at hx
  exact (profile_pos_iff H 3).mpr (by omega)

private theorem ternary_kernel : kernel 3 = X ^ 1 + X ^ 2 + X ^ 3 - 1 := by
  norm_num [kernel, Finset.sum_range_succ]

private theorem gapGain_formulas {H : Word} (h1 : profile (some H) 1 = 1)
    (h2 : profile (some H) 2 = 2) :
    (∀ i < 3, gainRank 3 H i = 0) ∧
      gainRank 3 H 3 = 4 - profile (some H) 3 ∧
      gainRank 3 H 4 = 3 + profile (some H) 3 - profile (some H) 4 ∧
      gainRank 3 H 5 = 2 + profile (some H) 3 + profile (some H) 4 - profile (some H) 5 := by
  have he (i : ℕ) : gainRank 3 H i = coeff i (1 + (X^1 * hostSeries H + X^2 * hostSeries H +
      X^3 * hostSeries H - hostSeries H)) := by
    rw [gainRank, gain, ternary_kernel]
    apply congrArg (coeff i)
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
    · exact gain_coeff_zero 3 H
    all_goals rw [he]; norm_num [coeff_X_pow_mul', coeff_hostSeries, h1, h2]
  all_goals rw [he]; norm_num [coeff_X_pow_mul', coeff_hostSeries, h1, h2]
  all_goals ring

/-- The three initial nonzero coefficient bounds for a binary gap at ceiling three. -/
theorem gapGain_initial {H : Word} (hH : IsBinary H) (h2 : profile (some H) 2 = 2) :
    (∀ i < 3, gainRank 3 H i = 0) ∧ 1 ≤ gainRank 3 H 3 ∧
      gainRank 3 H 3 ≤ gainRank 3 H 4 ∧ 2 ≤ gainRank 3 H 5 := by
  have hf3 := profile3_pos hH h2
  have hsum := (profile_pos_iff H 3).mp hf3
  have h1 := profile_one (by omega : 0 < H.sum)
  obtain ⟨h0, h3, h4, h5⟩ := gapGain_formulas (H := H) h1 h2
  have hf3_le := binary_rank_bound H hH 1
  norm_num [h2, h1] at hf3_le
  have hf4_le := binary_rank_bound H hH 2
  have hf5_le := binary_rank_bound H hH 3
  refine ⟨h0, by linarith only [h3, hf3_le], ?_, by linarith only [h5, hf5_le]⟩
  by_cases h : 3 ≤ profile (some H) 3
  · norm_num [h2] at hf4_le
    linarith only [h3, h4, hf4_le, h]
  · obtain ⟨q, hq⟩ := exists_firstDeficit H hH
    have hq3 : q ≤ 3 := by
      by_contra! hn
      have ht := hq.1 3 hn
      rw [show binaryFib 4 = 3 by norm_num [binaryFib, Nat.fib]] at ht
      linarith
    have ht := binary_after_deficit H hH q hq 3 (by omega)
    norm_num [binaryRatio, h2] at ht
    have hf4 := (div_le_iff₀ hf3).mp ht
    have hlo : 1 ≤ profile (some H) 3 := by
      rw [profile_eq_card] at hf3 ⊢
      exact_mod_cast (show 1 ≤ (wordsOfWeight H 3).card by exact_mod_cast hf3)
    -- On [1,3] the quadratic bound for f₄ is stronger than 2f₃ − 1.
    have hquad := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hf3_le)
    linarith only [h3, h4, hf4, hquad]

private def shiftedGap (H : Word) : PowerSeries ℝ :=
  mk fun i => gainRank 3 H (3 + i)

private def shiftedProduct (gs : List Word) : PowerSeries ℝ :=
  (gs.map shiftedGap).prod

private structure Shape (F : PowerSeries ℝ) : Prop where
  nonnegative : NonnegativeSeries F
  head : 1 ≤ coeff 0 F
  next : coeff 0 F ≤ coeff 1 F
  third : 2 ≤ coeff 2 F

private theorem shape_gap {H : Word} (hbin : IsBinary H) (h2 : profile (some H) 2 = 2) :
    Shape (shiftedGap H) := by
  obtain ⟨_, h3, h4, h5⟩ := gapGain_initial hbin h2
  have hY : Bounded 3 H := fun a ha => (hbin.bounded a ha).trans (by omega)
  constructor
  · intro i
    simpa only [shiftedGap, coeff_mk] using gainRank_nonneg hY (3+i)
  · simpa only [shiftedGap, coeff_mk] using h3
  · simpa only [shiftedGap, coeff_mk] using h4
  · simpa only [shiftedGap, coeff_mk] using h5

private theorem shape_mul {F G : PowerSeries ℝ} (hF : Shape F) (hG : Shape G) :
    Shape (F * G) ∧ 2 * coeff 0 (F * G) ≤ coeff 1 (F * G) ∧ 5 ≤ coeff 2 (F * G) := by
  have e0 : coeff 0 (F * G) = coeff 0 F * coeff 0 G := by
    rw [coeff_mul_range]
    norm_num
  have e1 : coeff 1 (F * G) = coeff 0 F * coeff 1 G + coeff 1 F * coeff 0 G := by
    rw [coeff_mul_range]
    norm_num [Finset.sum_range_succ]
  have e2 : coeff 2 (F * G) =
      coeff 0 F * coeff 2 G + coeff 1 F * coeff 1 G + coeff 2 F * coeff 0 G := by
    rw [coeff_mul_range]
    norm_num [Finset.sum_range_succ]
  have hh : 1 ≤ coeff 0 (F * G) := by
    rw [e0]
    simpa only [one_mul] using mul_le_mul hF.head hG.head zero_le_one (hF.nonnegative 0)
  have hn : 2 * coeff 0 (F * G) ≤ coeff 1 (F * G) := by
    rw [e0, e1]
    have h1 := mul_le_mul_of_nonneg_left hG.next (hF.nonnegative 0)
    have h2 := mul_le_mul_of_nonneg_right hF.next (hG.nonnegative 0)
    linarith only [h1, h2]
  have ht : 5 ≤ coeff 2 (F * G) := by
    rw [e2]
    have h1 := mul_le_mul hF.head hG.third (by norm_num : (0:ℝ)≤2) (hF.nonnegative 0)
    have h2 := mul_le_mul (hF.head.trans hF.next) (hG.head.trans hG.next)
      zero_le_one (hF.nonnegative 1)
    have h3 := mul_le_mul hF.third hG.head zero_le_one (hF.nonnegative 2)
    linarith only [h1, h2, h3]
  refine ⟨⟨nonnegative_mul hF.nonnegative hG.nonnegative, hh, ?_, ?_⟩, hn, ht⟩
  · linarith only [hh, hn]
  · linarith only [ht]

private theorem shape_list {gs : List Word} (hgs : gs ≠ [])
    (hbin : ∀ H ∈ gs, IsBinary H) (h2 : ∀ H ∈ gs, profile (some H) 2 = 2) :
    Shape (shiftedProduct gs) := by
  induction gs with
  | nil => contradiction
  | cons H gs ih =>
      have hH := shape_gap (hbin H (by simp)) (h2 H (by simp))
      by_cases hg : gs = []
      · subst gs
        simpa [shiftedProduct] using hH
      · exact (shape_mul hH (ih hg (fun K h => hbin K (by simp [h]))
          (fun K h => h2 K (by simp [h])))).1

private theorem shifted_factor {H : Word} (hbin : IsBinary H) (h2 : profile (some H) 2 = 2) :
    gain 3 H = X ^ 3 * shiftedGap H := by
  ext n
  rw [coeff_X_pow_mul']
  by_cases hn : 3 ≤ n
  · rw [ite_eq_left hn, shiftedGap, coeff_mk, show 3+(n-3)=n by omega]
  · rw [ite_eq_right hn]
    exact (gapGain_initial hbin h2).1 n (by omega)

private theorem list_factored (gs : List Word) (hbin : ∀ H ∈ gs, IsBinary H)
    (h2 : ∀ H ∈ gs, profile (some H) 2 = 2) :
    (gs.map (gain 3)).prod = X ^ (3 * gs.length) * shiftedProduct gs := by
  induction gs with
  | nil => simp [shiftedProduct]
  | cons H gs ih =>
      rw [List.map_cons, List.prod_cons, shifted_factor (hbin H (by simp)) (h2 H (by simp)),
        ih (fun K h => hbin K (by simp [h])) (fun K h => h2 K (by simp [h]))]
      simp only [List.length_cons, shiftedProduct, List.map_cons, List.prod_cons,
        Nat.mul_succ, pow_add]
      ring

/-- A ternary gain has a first positive rank and two controlled successors. -/
structure GainStart (Y : Word) (n : ℕ) : Prop where
  zero : ∀ i < n, gainRank 3 Y i = 0
  head : 1 ≤ gainRank 3 Y n
  next : 2 * gainRank 3 Y n ≤ gainRank 3 Y (n + 1)
  third : 5 ≤ gainRank 3 Y (n + 2)

/-- At least two binary gaps give the required first three ternary gain coefficients. -/
theorem joinGain_start {gs : List Word} (hgs : 2 ≤ gs.length)
    (hbin : ∀ H ∈ gs, IsBinary H) (h2 : ∀ H ∈ gs, profile (some H) 2 = 2) :
    GainStart (joinGaps gs) (3 * gs.length) := by
  cases gs with
  | nil => simp at hgs
  | cons H gs =>
      have hne : gs ≠ [] := by rintro rfl; simp at hgs
      let n := 3 * (H :: gs).length
      have hshape := shape_mul (shape_gap (hbin H (by simp)) (h2 H (by simp)))
        (shape_list hne (fun K h => hbin K (by simp [h])) (fun K h => h2 K (by simp [h])))
      have he : gain 3 (joinGaps (H :: gs)) =
          X ^ n * (shiftedGap H * shiftedProduct gs) := by
        rw [joinGaps_gain (by simp) hbin, list_factored _ hbin h2]
        rfl
      have hcoeff (i : ℕ) : gainRank 3 (joinGaps (H :: gs)) (n+i) =
          coeff i (shiftedGap H * shiftedProduct gs) := by
        rw [gainRank, he, coeff_X_pow_mul', ite_eq_left (by omega : n ≤ n+i),
          show n+i-n=i by omega]
      change GainStart (joinGaps (H :: gs)) n
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [gainRank, he, coeff_X_pow_mul', ite_eq_right (by omega : ¬n ≤ i)]
      · exact (hcoeff 0).symm ▸ hshape.1.head
      · rw [hcoeff 1, ← Nat.add_zero n, hcoeff 0]
        exact hshape.2.1
      · rw [hcoeff 2]
        exact hshape.2.2

end

end VatterTernary

#print axioms VatterTernary.gapGain_initial

#print axioms VatterTernary.joinGain_start

