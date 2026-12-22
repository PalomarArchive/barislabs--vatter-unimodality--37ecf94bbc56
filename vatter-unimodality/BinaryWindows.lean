module

public import BinaryDeficit

/-!
# Binary tilted windows

The two formulas are the coefficient forms of the binary join. At the
transition between them, the coefficient at rank one of a nonempty arm
is used explicitly.
-/

@[expose] public section


namespace Vatter

open PowerSeries

/-- Ordinary tilted rank, with the original rank-zero coefficient. -/
noncomputable def binaryTilt (H : Word) (r : ℝ) (i : ℕ) : ℝ :=
  coeff i (tiltFactor r * hostSeries H)

@[simp] theorem binaryTilt_zero (H : Word) (r : ℝ) : binaryTilt H r 0 = 1 := by
  simp [binaryTilt]

theorem binaryTilt_succ (H : Word) (r : ℝ) (n : ℕ) :
    binaryTilt H r (n+1) = profile (some H) (n+1) - r * profile (some H) n := by
  simp [binaryTilt]

theorem binaryTilt_one (H : Word) (r : ℝ) (h : 0 < H.sum) : binaryTilt H r 1 = 1-r := by
  rw [show (1 : ℕ) = 0+1 by rfl, binaryTilt_succ, profile_one h, profile_zero, mul_one]

private theorem binaryTilt_join_coeff (H : Word) (r : ℝ) (g n : ℕ) (hH : IsBinary H) :
    binaryTilt (H ++ 2 :: unitHost g) r (n+2) =
      (if n+2 ≤ g then 1 else 0) - r * (if n+1 ≤ g then 1 else 0) +
        (if g+1 ≤ n+2 then binaryTilt H r (n+2-(g+1)) else 0) +
        ∑ i ∈ Finset.range (n+1), if n-i ≤ g then binaryTilt H r i else 0 := by
  unfold binaryTilt
  rw [binary_join H g hH]
  have hr : tiltFactor r *
      (intervalSeries (g+1) + (X^(g+1) + X^2 * intervalSeries (g+1)) * hostSeries H) =
      tiltFactor r * intervalSeries (g+1) +
        X^(g+1) * (tiltFactor r * hostSeries H) +
        X^2 * ((tiltFactor r * hostSeries H) * intervalSeries (g+1)) := by ring
  rw [hr, map_add, map_add, coeff_tilt_succ, coeff_intervalSeries, coeff_intervalSeries,
    coeff_X_pow_mul', coeff_X_pow_mul]
  simp only [Nat.lt_succ_iff]
  congr 1
  rw [coeff_mul_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp

theorem binaryTilt_join_zero (H : Word) (r : ℝ) (n : ℕ) (hH : IsBinary H) :
    binaryTilt (H ++ 2 :: unitHost 0) r (n+2) = binaryTilt H r n + binaryTilt H r (n+1) := by
  rw [binaryTilt_join_coeff H r 0 n hH]
  rw [ite_eq_right (by omega : ¬n+2 ≤ 0), ite_eq_right (by omega : ¬n+1 ≤ 0),
    ite_eq_left (by omega : 0+1 ≤ n+2), show n+2-(0+1) = n+1 by omega]
  simp only [mul_zero, sub_zero, zero_add]
  rw [Finset.sum_eq_single n]
  · simp [add_comm]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rw [ite_eq_right (by omega)]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem binaryTilt_join_low (H : Word) (r : ℝ) (g n : ℕ)
    (hH : IsBinary H) (hk : n+2 ≤ g+1) :
    binaryTilt (H ++ 2 :: unitHost g) r (n+2) =
      1-r + ∑ i ∈ Finset.range (n+1), binaryTilt H r i := by
  rw [binaryTilt_join_coeff H r g n hH]
  have hs : (∑ i ∈ Finset.range (n+1), if n-i ≤ g then binaryTilt H r i else 0) =
      ∑ i ∈ Finset.range (n+1), binaryTilt H r i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_left (by omega)]
  rw [hs, ite_eq_left (by omega : n+1 ≤ g)]
  by_cases he : n+2 ≤ g
  · rw [ite_eq_left he, ite_eq_right (by omega : ¬g+1 ≤ n+2)]
    simp
  · rw [ite_eq_right he, ite_eq_left (by omega : g+1 ≤ n+2), show n+2-(g+1) = 0 by omega,
      binaryTilt_zero]
    ring

theorem binaryTilt_join_high (H : Word) (r : ℝ) (g j : ℕ)
    (hH : IsBinary H) :
    binaryTilt (H ++ 2 :: unitHost g) r (g+j+2) =
      (∑ i ∈ Finset.range (g+1), binaryTilt H r (j+i)) + binaryTilt H r (j+1) := by
  rw [binaryTilt_join_coeff H r g (g+j) hH]
  rw [ite_eq_right (by omega : ¬g+j+2 ≤ g), ite_eq_right (by omega : ¬g+j+1 ≤ g),
    ite_eq_left (by omega : g+1 ≤ g+j+2), show g+j+2-(g+1) = j+1 by omega]
  simp only [mul_zero, sub_zero, zero_add]
  rw [add_comm, show g+j+1 = j+(g+1) by omega, Finset.sum_range_add]
  have hm : (∑ i ∈ Finset.range j, if g+j-i ≤ g then binaryTilt H r i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [ite_eq_right (by omega)]
  rw [hm, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [ite_eq_left (by omega)]

theorem binaryTilt_join_low_step (H : Word) (r : ℝ) (g n : ℕ)
    (hH : IsBinary H) (hH0 : 0 < H.sum) (hk : n+2 ≤ g+1) :
    binaryTilt (H ++ 2 :: unitHost g) r (n+3) =
      binaryTilt (H ++ 2 :: unitHost g) r (n+2) + binaryTilt H r (n+1) := by
  rw [binaryTilt_join_low H r g n hH hk]
  by_cases h : n+3 ≤ g+1
  · rw [show n+3 = (n+1)+2 by omega, binaryTilt_join_low H r g (n+1) hH (by omega),
      Finset.sum_range_succ]
    ring
  · have hg : g = n+1 := by omega
    subst g
    rw [show n+3 = (n+1)+0+2 by omega, binaryTilt_join_high H r (n+1) 0 hH,
      zero_add, binaryTilt_one H r hH0]
    simp only [zero_add, Finset.sum_range_succ]
    ring

theorem binaryTilt_join_high_step (H : Word) (r : ℝ) (g j : ℕ)
    (hH : IsBinary H) :
    binaryTilt (H ++ 2 :: unitHost g) r (g+j+3) =
      binaryTilt (H ++ 2 :: unitHost g) r (g+j+2) + binaryTilt H r (g+j+1) -
        (binaryTilt H r j + binaryTilt H r (j+1) - binaryTilt H r (j+2)) := by
  rw [show g+j+3 = g+(j+1)+2 by omega, binaryTilt_join_high H r g (j+1) hH,
    binaryTilt_join_high H r g j hH]
  have h := Finset.sum_range_succ (f := fun i => binaryTilt H r (j+i)) (g+1)
  rw [Finset.sum_range_succ'] at h
  simp only [add_zero] at h
  simp only [show ∀ i : ℕ, j+1+i = j+(i+1) by intros; omega,
    show j+1+1 = j+2 by omega]
  linarith only [h, show binaryTilt H r (j+(g+1)) = binaryTilt H r (g+j+1) by
    congr 1; omega]

end Vatter
