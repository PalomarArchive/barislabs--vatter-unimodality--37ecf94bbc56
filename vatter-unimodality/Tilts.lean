module

public import FallAlgebra

/-! Section 10: rank weights, sharp geometric rescaling and reversal. -/

@[expose] public section


namespace Vatter

open PowerSeries

noncomputable section

/-- The fitting-list ranks multiplied by real weights at the same indices. -/
def weightedRanks (X : Word) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  profile (some X) i * w i

/-- The weighted rank sequence still vanishes above the host weight. -/
theorem weightedRanks_zero_above {X : Word} (w : ℕ → ℝ) {i : ℕ} (hi : X.sum < i) :
    weightedRanks X w i = 0 := by
  simp [weightedRanks, (profile_eq_zero_iff X i).mpr hi]

/-- Weights positive on the support preserve the exact support of the rank profile. -/
theorem weightedRanks_pos_iff {X : Word} {w : ℕ → ℝ}
    (hw : ∀ i ≤ X.sum, 0 < w i) (i : ℕ) :
    0 < weightedRanks X w i ↔ i ≤ X.sum := by
  by_cases hi : i ≤ X.sum
  · simp [hi, weightedRanks, mul_pos ((profile_pos_iff X i).mpr hi) (hw i hi)]
  · simp [hi, weightedRanks_zero_above w (lt_of_not_ge hi)]

private theorem weightedRanks_nonneg {X : Word} {w : ℕ → ℝ}
    (hw : ∀ i ≤ X.sum, 0 < w i) (i : ℕ) : 0 ≤ weightedRanks X w i := by
  by_cases hi : i ≤ X.sum
  · exact ((weightedRanks_pos_iff hw i).mpr hi).le
  · rw [weightedRanks_zero_above w (lt_of_not_ge hi)]

private theorem rankUnimodal_of_propagation (g : ℕ → ℝ) (hfirst : g 0 ≤ g 1)
    (hex : ∃ n, g (n+2) ≤ g (n+1))
    (hstep : ∀ n, g (n+2) ≤ g (n+1) → g (n+3) ≤ g (n+2)) :
    RankUnimodal g := by
  let k := Nat.find hex
  refine ⟨k+1, ?_, ?_⟩
  · intro j hj
    rcases j with _ | j
    · exact hfirst
    · exact (lt_of_not_ge (Nat.find_min hex (show j < k by omega))).le
  · have htail (n : ℕ) : g (k+n+2) ≤ g (k+n+1) := by
      induction n with
      | zero => exact Nat.find_spec hex
      | succ n ih => exact hstep (k+n) ih
    intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_right_comm k 1 n]
    exact htail n

/-- Positive nondecreasing log-concave weights on the finite support preserve unimodality. -/
theorem weightedRanks_unimodal_of_ordinary (X : Word) (hO : OrdinaryCondition X)
    (w : ℕ → ℝ) (hw : ∀ i ≤ X.sum, 0 < w i)
    (hmono : ∀ i < X.sum, w i ≤ w (i+1))
    (hlog : ∀ i, i+2 ≤ X.sum → w i*w (i+2) ≤ (w (i+1))^2) :
    RankUnimodal (weightedRanks X w) := by
  let f := profile (some X)
  let g := weightedRanks X w
  have hn := weightedRanks_nonneg hw
  by_cases hN : X.sum = 0
  · refine ⟨0, by omega, fun i _ => ?_⟩
    rw [weightedRanks_zero_above w (show X.sum < i+1 by omega)]
    exact hn i
  have hfirst : g 0 ≤ g 1 := by
    simp only [g, weightedRanks, profile_zero, profile_one (show 0 < X.sum by omega), one_mul]
    exact hmono 0 (by omega)
  refine rankUnimodal_of_propagation g hfirst ⟨X.sum, ?_⟩ ?_
  · rw [show g (X.sum+2) = 0 from weightedRanks_zero_above w (by omega)]
    exact hn _
  intro n h
  by_cases hs : n+3 ≤ X.sum
  · have hfp := (profile_pos_iff X (n+1)).mpr (by omega)
    have hwp := hw (n+1) (by omega)
    have hfm : f (n+2) ≤ f (n+1) := by
      apply le_of_mul_le_mul_right _ hwp
      exact (mul_le_mul_of_nonneg_left (hmono (n+1) (by omega)) (profile_nonneg X _)).trans h
    -- Multiplying the two determinant inequalities avoids division at the support boundary.
    have hdet := mul_le_mul (hO n hfm) (hlog (n+1) hs)
      (mul_nonneg hwp.le (hw _ hs).le) (sq_nonneg (f (n+2)))
    have hdet' : g (n+1)*g (n+3) ≤ (g (n+2))^2 := by
      simpa only [g, weightedRanks, mul_mul_mul_comm, mul_pow] using hdet
    apply le_of_mul_le_mul_left _ (mul_pos hfp hwp)
    exact hdet'.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right h (hn _))
  · rw [show g (n+3) = 0 from weightedRanks_zero_above w (lt_of_not_ge hs)]
    exact hn _

/-- The coefficients of the geometrically rescaled host series. -/
def geometricRanks (X : Word) (q : ℝ) (i : ℕ) : ℝ :=
  coeff i (rescale q (hostSeries X))

/-- Rescaling multiplies the coefficient of degree i by the i-th power of the scale. -/
theorem geometricRanks_apply (X : Word) (q : ℝ) (i : ℕ) :
    geometricRanks X q i = profile (some X) i*q^i := by
  simp [geometricRanks, mul_comm]

/-- Strictly positive rescaling preserves full support. -/
theorem geometricRanks_pos_iff (X : Word) {q : ℝ} (hq : 0 < q) (i : ℕ) :
    0 < geometricRanks X q i ↔ i ≤ X.sum := by
  rw [geometricRanks_apply]
  exact weightedRanks_pos_iff (w := fun n => q^n) (fun n _ => pow_pos hq n) i

/-- At scale zero there is only the unit constant coefficient. -/
theorem geometricRanks_zero (X : Word) (i : ℕ) :
    geometricRanks X 0 i = if i = 0 then 1 else 0 := by
  cases i <;> simp [geometricRanks_apply]

private theorem geometricRanks_nonneg (X : Word) {q : ℝ} (hq : 0 ≤ q) (i : ℕ) :
    0 ≤ geometricRanks X q i := by
  rw [geometricRanks_apply]
  exact mul_nonneg (profile_nonneg X i) (pow_nonneg hq i)

private theorem profile_succ_le_twice (X : Word) (i : ℕ) :
    profile (some X) (i+1) ≤ 2*profile (some X) i := by
  cases i with
  | zero =>
      rw [profile_zero]
      by_cases hw : 0 < X.sum
      · norm_num [profile_one hw]
      · norm_num [(profile_eq_zero_iff X 1).mpr (by omega)]
  | succ i =>
      have hh : profile (some X) (i+2) ≤
          realRatio X (i+1)*profile (some X) (i+1) := by
        unfold profile realRatio
        exact_mod_cast rank_le_ratio_mul X i
      exact hh.trans (mul_le_mul_of_nonneg_right (realRatio_le_two X _) (profile_nonneg X _))

/-- At scales up to one half the rescaled ranks are weakly decreasing from degree zero. -/
theorem geometricRanks_antitone_small (X : Word) {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/2) :
    Antitone (geometricRanks X q) := by
  apply antitone_nat_of_succ_le
  intro i
  have hh : profile (some X) (i+1)*q ≤ profile (some X) i := by
    have h₁ := mul_le_mul_of_nonneg_left hs (profile_nonneg X (i+1))
    linarith only [h₁, profile_succ_le_twice X i]
  rw [geometricRanks_apply, geometricRanks_apply, pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg hq i)

/-- Scales at least one are the increasing log-concave case of the weight theorem. -/
theorem geometricRanks_unimodal_large {X : Word} (hO : OrdinaryCondition X)
    {q : ℝ} (hq : 1 ≤ q) : RankUnimodal (geometricRanks X q) := by
  have he : geometricRanks X q = weightedRanks X (fun n => q^n) :=
    funext (geometricRanks_apply X q)
  rw [he]
  exact weightedRanks_unimodal_of_ordinary X hO (fun n => q^n)
    (fun n _ => pow_pos (zero_lt_one.trans_le hq) n)
    (fun n _ => by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hq)
    (fun n _ => by
      rw [pow_two, ← pow_add, ← pow_add, show n+(n+2)=(n+1)+(n+1) by omega])

/-- Every nonnegative scale is unimodal for profiles constant on their support. -/
theorem ConstantProfile.geometricRanks_unimodal {X : Word} (hX : ConstantProfile X)
    {q : ℝ} (hq : 0 ≤ q) : RankUnimodal (geometricRanks X q) := by
  obtain h | h := le_total q 1
  · refine ⟨0, by omega, fun i _ => ?_⟩
    by_cases hi : i+1 ≤ X.sum
    · simpa only [geometricRanks_apply, hX (i+1), hX i, ite_eq_left hi,
        ite_eq_left (show i ≤ X.sum by omega), one_mul, pow_succ]
        using mul_le_of_le_one_right (pow_nonneg hq i) h
    · have hnon := geometricRanks_nonneg X hq i
      simpa [geometricRanks_apply, hX (i+1), hi] using hnon
  · exact geometricRanks_unimodal_large hX.ordinary h

private theorem geometricRanks_forbidden {X : Word} (hX : PositiveHost X)
    (hc : ¬ ConstantProfile X) {q : ℝ} (hl : 1/2 < q) (hr : q < 1) :
    ¬ RankUnimodal (geometricRanks X q) := by
  have hXn : X ≠ [] := fun h => hc (h ▸ constantProfile_empty)
  have h₁ : geometricRanks X q 1 = q := by
    simp [geometricRanks_apply, profile_one (hX.sum_pos hXn)]
  -- The first three coefficients form the strict valley 1 > q < 2q².
  rintro ⟨_ | k, hup, hdown⟩
  · have h : geometricRanks X q 2 ≤ geometricRanks X q 1 := hdown 1 (by decide)
    rw [h₁, geometricRanks_apply, profile_two_nonconstant hX hc] at h
    linarith only [h, mul_lt_mul_of_pos_right hl (by linarith only [hl] : 0 < q)]
  · apply hr.not_ge
    simpa [h₁, geometricRanks_apply] using hup 0 (Nat.zero_lt_succ k)

/-- The exact nonnegative scales for unimodality, including the constant-profile exception. -/
theorem geometricRanks_unimodal_iff_of_ordinary {X : Word} (hX : PositiveHost X)
    (hO : OrdinaryCondition X) {q : ℝ} (hq : 0 ≤ q) :
    RankUnimodal (geometricRanks X q) ↔ ConstantProfile X ∨ q ≤ 1/2 ∨ 1 ≤ q := by
  constructor
  · intro hu
    by_contra! h
    exact geometricRanks_forbidden hX h.1 h.2.1 h.2.2 hu
  · rintro (hc | hs | hl)
    · exact hc.geometricRanks_unimodal hq
    · exact ⟨0, by omega, fun i _ => geometricRanks_antitone_small X hq hs (by omega)⟩
    · exact geometricRanks_unimodal_large hO hl

/-- Reversal on the finite support, extended by zero at larger indices. -/
def reverseRanks (N : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ N then f (N-i) else 0

/-- Log-concavity at an interior rank whose next coefficient is larger. -/
def BarrierLogConcave (N : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i, 0 < i → i < N → f i < f (i+1) → f (i-1)*f (i+1) ≤ (f i)^2

/-- The reversed ordinary rank profile satisfies the barrier inequality on its support. -/
theorem barrierLogConcave_reverse_profile_of_ordinary (X : Word) (hO : OrdinaryCondition X) :
    BarrierLogConcave X.sum (reverseRanks X.sum (profile (some X))) := by
  intro i hi hN hrise
  have h₁ : i+1 ≤ X.sum := by omega
  simp only [reverseRanks, ite_eq_left h₁, ite_eq_left hN.le, ite_eq_left (show i-1 ≤ X.sum by omega)]
    at hrise ⊢
  let k := X.sum-i
  have hk : 1 ≤ k := by omega
  -- A strict fall into rank one is impossible, so the ordinary condition applies.
  have hk₂ : 2 ≤ k := by
    by_contra! hk₂
    have h : X.sum-i=1 := by omega
    rw [h, show X.sum-(i+1)=0 by omega, profile_zero, profile_one (by omega)] at hrise
    exact (lt_irrefl _) hrise
  have hdet := hO (k-2)
  rw [show k-2+2=X.sum-i by omega, show k-2+1=X.sum-(i+1) by omega,
    show k-2+3=X.sum-(i-1) by omega] at hdet
  rw [mul_comm]
  exact hdet hrise.le

/-- Reversal changes the scale to its reciprocal, with a constant multiplier. -/
theorem reverse_geometricRanks (X : Word) {q : ℝ} (hq : q ≠ 0) (i : ℕ) :
    reverseRanks X.sum (geometricRanks X q) i =
      q^X.sum * (reverseRanks X.sum (profile (some X)) i * (q⁻¹)^i) := by
  by_cases hi : i ≤ X.sum
  · simp only [reverseRanks, ite_eq_left hi, geometricRanks_apply, pow_sub₀ q hq hi, inv_pow]
    exact mul_left_comm _ _ _
  · simp [reverseRanks, hi]

end

end Vatter
