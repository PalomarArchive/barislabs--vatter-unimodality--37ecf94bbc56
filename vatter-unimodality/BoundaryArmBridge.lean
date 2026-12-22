module

public import BoundaryFormulas
public import HighSmoothing
public import PairInterface
public import Mathlib.Tactic.IntervalCases

/-! The selected boundary formulas on the actual profile of a host. -/

@[expose] public section


namespace VatterBoundaryArm

open PowerSeries Vatter VatterSigns VatterHigh

noncomputable section

def rankNat (X : Option Word) (i : ℕ) : ℕ :=
  X.elim 0 fun Y => (wordsOfWeight Y i).card

def initialRanks (X : Option Word) (n : ℕ) : List ℕ :=
  (List.range n).map (rankNat X)

def boundaryRanks (M : ℕ) (Y : Word) : List ℕ :=
  initialRanks (some Y) (M+2)

theorem boundaryRankNat {M i : ℕ} (_hM : M ≤ 5) (hi : i ≤ M+1) (Y : Word) :
    rankAt (boundaryRanks M Y) i = rankNat (some Y) i := by
  simp [boundaryRanks, rankAt, initialRanks, List.getElem?_map,
    List.getElem?_range (by omega : i < M+2)]

theorem boundaryRank_real {M i : ℕ} (hM : M ≤ 5) (hi : i ≤ M+1) (Y : Word) :
    (rankAt (boundaryRanks M Y) i : ℝ) = profile (some Y) i := by
  rw [boundaryRankNat hM hi]
  exact (profile_eq_card Y i).symm

private theorem rankNat_real (Y : Word) (k : ℕ) :
    (rankNat (some Y) k : ℝ) = profile (some Y) k := (profile_eq_card Y k).symm

theorem boundary_profileGain {M i : ℕ} (hM : 3 ≤ M) (hM' : M ≤ 5)
    (hi : 1 ≤ i) (hi' : i ≤ M+1) (Y : Word) :
    profileGain M (boundaryRanks M Y) i = gainRank M Y i := by
  have hg (k : ℕ) : gainRank M Y (k+1) =
      realCum Y k - profile (some Y) (k+1) - (if M ≤ k then realCum Y (k-M) else 0) := by
    rw [gainRank_succ, sub_mul, realRatio_mul, realCum_succ]
    ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [hg, boundaryRanks]
  have hkb : k ≤ M := by omega
  interval_cases M <;> interval_cases k <;>
    norm_num [profileGain, rankAt, initialRanks, List.range_succ, Finset.sum_range_succ,
      realCum_eq_sum, rankNat_real] <;> ring

theorem boundary_appliedGain {M : ℕ} (hM : 3 ≤ M) (hM' : M ≤ 5) (Y : Word) (b R : ℝ) :
    boundaryGain M (boundaryRanks M Y) b R = appliedGainCoeff M b R Y (M+1) := by
  have h (f : ℕ → ℝ) (n : ℕ) : prefixSum f n = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp [prefixSum]
    | succ n ih => rw [prefixSum, Finset.sum_range_succ, ih]
  rw [appliedGain_sub M b R Y (by omega), Nat.add_sub_cancel, boundaryGain,
    boundary_profileGain hM hM' (by omega) le_rfl, h]
  have he : geomGain M b Y M =
      ∑ i ∈ Finset.range M, profileGain M (boundaryRanks M Y) (i+1) * b ^ (M-(i+1)) := by
    rw [geomGain, mul_comm, coeff_mul_range, Finset.sum_range_succ', gain_coeff_zero,
      zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hh := Finset.mem_range.mp hi
    rw [coeff_geomSeries, boundary_profileGain hM hM' (by omega) (by omega)]
  rw [he]

theorem boundary_prefixRate {M : ℕ} (hM : 3 ≤ M) (hM' : M ≤ 5) (Y : Word) :
    (prefixRate M (boundaryRanks M Y) : ℝ) = realRatio Y M := by
  have hreal : realRatio Y M = realCum Y (M+1) / realCum Y M := by
    rw [← realRatio_mul, mul_div_cancel_right₀ _ (realCum_pos Y M).ne']
  rw [hreal, boundaryRanks, prefixRate, Rat.cast_div]
  interval_cases M <;> norm_num [initialRanks, List.range_succ, Finset.sum_range_succ,
    realCum_eq_sum, rankNat_real] <;> ring

theorem boundary_windowRate {M d : ℕ} (hM : 3 ≤ M) (hM' : M ≤ 5)
    (hd : 1 ≤ d) (hd' : d ≤ M) (Y : Word) :
    (windowRate (boundaryRanks M Y) (M+1) d : ℝ) = witnessWindowRatio Y (M+1) d := by
  rw [boundaryRanks, windowRate, Rat.cast_div, witnessWindowRatio]
  interval_cases M <;> interval_cases d <;>
    norm_num [initialRanks, List.range_succ, Finset.sum_range_succ, witnessWindowSum,
      rankNat_real] <;>
    ring

theorem boundary_window_le {M d : ℕ} (hM : 3 ≤ M) (hM' : M ≤ 5)
    (hd : 1 ≤ d) (hd' : d ≤ M) (Y : Word) :
    witnessWindowRatio Y (M+1) d ≤ (largestWindow M (boundaryRanks M Y) : ℝ) := by
  rw [← boundary_windowRate hM hM' hd hd' Y, Rat.cast_le]
  let p := boundaryRanks M Y
  change windowRate p (M+1) d ≤ largestWindow M p
  interval_cases M <;> interval_cases d <;>
    simp [largestWindow, List.range_succ]

end

end VatterBoundaryArm

#print axioms VatterBoundaryArm.boundary_appliedGain
#print axioms VatterBoundaryArm.boundary_prefixRate
#print axioms VatterBoundaryArm.boundary_window_le

