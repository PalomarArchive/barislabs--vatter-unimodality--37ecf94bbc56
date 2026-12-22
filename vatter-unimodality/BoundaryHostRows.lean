module

public import BoundaryRows
public import BoundaryArmBridge

/-! Extracting a certified floor row from an arbitrary bounded positive host. -/

@[expose] public section


namespace VatterBoundaryArm

open PowerSeries Vatter VatterSigns VatterHigh

noncomputable section

private theorem rankNat_profile (Y : Word) (i : ℕ) :
    (rankNat (some Y) i : ℝ) = profile (some Y) i := (profile_eq_card Y i).symm

private theorem initialRanks_snoc (Y : Word) (n : ℕ) :
    initialRanks (some Y) (n+1) = initialRanks (some Y) n ++ [rankNat (some Y) n] := by
  simp [initialRanks, List.range_succ]

private def prefixCum (Y : Word) (n : ℕ) : ℕ :=
  (initialRanks (some Y) (n+1)).sum

private theorem prefixCum_real (Y : Word) (n : ℕ) : (prefixCum Y n : ℝ) = realCum Y n := by
  induction n with
  | zero =>
      simp [prefixCum, initialRanks, rankNat_profile]
  | succ n ih =>
      unfold prefixCum at ih ⊢
      rw [initialRanks_snoc, List.sum_append, List.sum_singleton, Nat.cast_add,
        rankNat_profile, ih, realCum_succ]

private theorem prefixCum_pos (Y : Word) (n : ℕ) : 0 < prefixCum Y n := by
  exact_mod_cast (show (0:ℝ) < (prefixCum Y n : ℝ) by rw [prefixCum_real]; exact realCum_pos Y n)

private theorem nextRankLimit_initial (Y : Word) {n : ℕ} (hn : 1 ≤ n) :
    nextRankLimit (initialRanks (some Y) (n+1)) =
      prefixCum Y n * rankNat (some Y) n / prefixCum Y (n-1) := by
  have hlen : (initialRanks (some Y) (n+1)).length - 1 = n := by simp [initialRanks]
  rw [nextRankLimit, hlen, prefixCum, prefixCum, show n-1+1=n by omega]
  unfold initialRanks rankAt
  rw [← List.map_take, List.take_range, min_eq_left (by omega),
    List.getElem?_map, List.getElem?_range (by omega : n < n+1)]
  rfl

private theorem next_rank_real (Y : Word) {n : ℕ} (hn : 1 ≤ n) :
    profile (some Y) (n+1) ≤ realRatio Y (n-1) * profile (some Y) n := by
  have h := profile_le_cumulativeRatio (by omega : 2≤n+1) Y
  rw [Nat.add_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right (realRatio_anti Y (by omega : n-1≤n))
    (profile_nonneg Y n))

private theorem next_rank_mul (Y : Word) {n : ℕ} (hn : 1 ≤ n) :
    rankNat (some Y) (n+1) * prefixCum Y (n-1) ≤ prefixCum Y n * rankNat (some Y) n := by
  have h := mul_le_mul_of_nonneg_right (next_rank_real Y hn) (realCum_nonneg Y (n-1))
  rw [mul_right_comm (realRatio Y (n-1)), realRatio_mul, show n-1+1=n by omega,
    ← prefixCum_real Y n, ← prefixCum_real Y (n-1),
    ← rankNat_profile Y (n+1), ← rankNat_profile Y n] at h
  exact_mod_cast h

private theorem rankNat_fits_prefix {Y : Word} {n : ℕ}
    (h2 : profile (some Y) 2 = 2) (hn : n+2 ≤ Y.sum) :
    initialRanks (some Y) (n+3) ∈ boundaryPrefixes n := by
  induction n with
  | zero =>
      have h₀ : rankNat (some Y) 0 = 1 := by
        exact_mod_cast ((rankNat_profile Y 0).trans (profile_zero Y))
      have h₁ : rankNat (some Y) 1 = 1 := by
        exact_mod_cast ((rankNat_profile Y 1).trans (profile_one (by omega : 0<Y.sum)))
      have h₂ : rankNat (some Y) 2 = 2 := by
        exact_mod_cast ((rankNat_profile Y 2).trans h2)
      simp [initialRanks, boundaryPrefixes, List.range_succ, h₀, h₁, h₂]
  | succ n ih =>
      have hp : 0 < rankNat (some Y) (n+3) := by
        exact_mod_cast (show (0:ℝ) < (rankNat (some Y) (n+3):ℝ) by
          rw [rankNat_profile]; exact (profile_pos_iff Y _).mpr (by omega))
      have hh : rankNat (some Y) (n+3) ≤ nextRankLimit (initialRanks (some Y) (n+3)) := by
        change rankNat (some Y) (n+2+1) ≤ nextRankLimit (initialRanks (some Y) (n+2+1))
        rw [nextRankLimit_initial Y (by omega), Nat.le_div_iff_mul_le (prefixCum_pos Y _)]
        exact next_rank_mul Y (by omega)
      change initialRanks (some Y) (n+3+1) ∈ boundaryPrefixes (n+1)
      rw [initialRanks_snoc, boundaryPrefixes, List.mem_flatMap]
      exact ⟨_, ih (by omega), List.mem_map.mpr ⟨rankNat (some Y) (n+3),
        List.mem_range'_1.mpr ⟨by omega,by omega⟩, rfl⟩⟩

/-- The boundary gain is the cumulative count less the two excluded terms. -/
theorem last_gain_formula (M : ℕ) (Y : Word) :
    gainRank M Y (M+1) = realCum Y M - profile (some Y) (M+1) - 1 := by
  rw [gainRank_succ, sub_mul, realRatio_mul, realCum_succ, ite_eq_left le_rfl, Nat.sub_self,
    realCum_zero]
  ring

/-- The final rank is exactly the computed floor whenever the real slack is below one. -/
private theorem final_rank_eq {M : ℕ} {Y : Word} (hM : 1 ≤ M)
    (hgap : realRatio Y (M-1) * profile (some Y) M - profile (some Y) (M+1) < 1) :
    rankNat (some Y) (M+1) = nextRankLimit (initialRanks (some Y) (M+1)) := by
  rw [nextRankLimit_initial Y hM]
  have hp := prefixCum_pos Y (M-1)
  apply le_antisymm ((Nat.le_div_iff_mul_le hp).mpr (next_rank_mul Y hM))
  have hprod := mul_lt_mul_of_pos_right (sub_lt_iff_lt_add.mp hgap) (realCum_pos Y (M-1))
  rw [mul_right_comm (realRatio Y (M-1)), realRatio_mul, show M-1+1=M by omega,
    add_comm (1:ℝ), ← prefixCum_real Y M, ← prefixCum_real Y (M-1),
    ← rankNat_profile Y M, ← rankNat_profile Y (M+1)] at hprod
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by exact_mod_cast hprod))

/-- The small certified table applies to the actual host only in the floor case. -/
theorem floor_row_of_host {M : ℕ} {Y : Word} (hM : 3 ≤ M) (hY : Bounded M Y)
    (h2 : profile (some Y) 2 = 2) (ho : OrdinaryCondition Y) (hsup : M+1 ≤ Y.sum)
    (hgap : realRatio Y (M-1) * profile (some Y) M - profile (some Y) (M+1) < 1) :
    boundaryRanks M Y ∈ floorRows M := by
  let p := initialRanks (some Y) (M+1)
  have ha : rankNat (some Y) (M+1) = nextRankLimit p := final_rank_eq (by omega) hgap
  have hp : p ∈ boundaryPrefixes (M-2) := by
    have h := rankNat_fits_prefix h2 (n := M-2) (by omega)
    simpa only [show M-2+3=M+1 by omega] using h
  have hpos : 0 < nextRankLimit p := by
    rw [← ha]
    exact_mod_cast (show (0:ℝ) < (rankNat (some Y) (M+1):ℝ) by
      rw [rankNat_profile]; exact (profile_pos_iff Y _).mpr hsup)
  have hless : nextRankLimit p < p.sum := by
    rw [← ha]
    have h := gainRank_nonneg hY (M+1)
    rw [last_gain_formula] at h
    exact_mod_cast (show (rankNat (some Y) (M+1):ℝ) < (prefixCum Y M:ℝ) by
      rw [rankNat_profile, prefixCum_real]
      linarith only [h])
  have hrow : boundaryRanks M Y = p ++ [nextRankLimit p] := by
    unfold boundaryRanks
    rw [show M+2=(M+1)+1 by omega, initialRanks_snoc, ha]
  rw [floorRows, List.mem_filterMap]
  refine ⟨p,hp,?_⟩
  have hO : (List.range' 2 (M-1)).all (fun i => decide (ordinaryRow (boundaryRanks M Y) i)) :=
    List.all_eq_true.mpr (fun i hi => by
      apply decide_eq_true_eq.mpr
      obtain ⟨hi2,hiM⟩ := List.mem_range'_1.mp hi
      have hRank (k : ℕ) (hk : k ≤ M+1) :
          (rankAt (boundaryRanks M Y) k : ℝ) = profile (some Y) k := by
        rw [boundaryRanks]
        simp [rankAt, initialRanks, List.getElem?_map,
          List.getElem?_range (show k<M+2 by omega), rankNat_profile]
      have hi := ho (i-2)
      rw [show i-2+2=i by omega, show i-2+1=i-1 by omega, show i-2+3=i+1 by omega,
        ← hRank i (by omega), ← hRank (i-1) (by omega), ← hRank (i+1) (by omega)] at hi
      exact_mod_cast hi)
  rw [hrow] at hO
  simp only [hpos, hless, hO, ite_true, and_self]
  rw [← hrow]

end

end VatterBoundaryArm

#print axioms VatterBoundaryArm.last_gain_formula
#print axioms VatterBoundaryArm.floor_row_of_host

