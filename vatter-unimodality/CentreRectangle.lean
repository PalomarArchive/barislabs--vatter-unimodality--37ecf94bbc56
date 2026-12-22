module

public import MaxSplit
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Coefficient rectangle for an uncapped centre

The two parts outside the rectangle are disjoint in the coefficient under
consideration. Splitting each series at its cut proves this directly.
-/

@[expose] public section


namespace Vatter

open PowerSeries

/-- Multiply by the formal factor with coefficients 1 and -t at degrees zero and one. -/
noncomputable def tiltFactor (t : ℝ) : PowerSeries ℝ := 1 - C t * X

@[simp] theorem coeff_tilt_zero (t : ℝ) (F : PowerSeries ℝ) :
    coeff 0 (tiltFactor t * F) = coeff 0 F := by
  simp [tiltFactor, sub_mul, mul_assoc]

@[simp] theorem coeff_tilt_succ (t : ℝ) (F : PowerSeries ℝ) (n : ℕ) :
    coeff (n+1) (tiltFactor t * F) = coeff (n+1) F - t * coeff n F := by
  simp [tiltFactor, sub_mul, mul_assoc, coeff_C_mul]

theorem coeff_mul_range (n : ℕ) (F G : PowerSeries ℝ) :
    coeff n (F * G) = ∑ i ∈ Finset.range (n+1), coeff i F * coeff (n-i) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i F * coeff j G)]

/-- Keep coefficients through degree u. -/
noncomputable def through (F : PowerSeries ℝ) (u : ℕ) : PowerSeries ℝ :=
  mk fun i => if i ≤ u then coeff i F else 0

/-- Keep coefficients strictly beyond degree u. -/
noncomputable def beyond (F : PowerSeries ℝ) (u : ℕ) : PowerSeries ℝ :=
  F - through F u

@[simp] theorem coeff_through (F : PowerSeries ℝ) (u i : ℕ) :
    coeff i (through F u) = if i ≤ u then coeff i F else 0 := coeff_mk _ _

@[simp] theorem coeff_beyond (F : PowerSeries ℝ) (u i : ℕ) :
    coeff i (beyond F u) = if i ≤ u then 0 else coeff i F := by
  simp [beyond]
  split_ifs <;> simp

theorem coeff_tail_mul_nonpos {F G : PowerSeries ℝ} {u v : ℕ}
    (hf : ∀ i > u, coeff i F ≤ 0) (hg : ∀ j ≤ v, 0 ≤ coeff j G) :
    coeff (u+v+1) (beyond F u * G) ≤ 0 := by
  rw [coeff_mul_range]
  apply Finset.sum_nonpos
  intro i hi
  rw [coeff_beyond]
  split_ifs with h
  · simp
  · exact mul_nonpos_of_nonpos_of_nonneg (hf i (by omega)) (hg (u+v+1-i) (by omega))

theorem coeff_two_tails_zero (K F G : PowerSeries ℝ) (u v : ℕ) :
    coeff (u+v+1) (beyond F u * (K * beyond G v)) = 0 := by
  rw [coeff_mul_range]
  apply Finset.sum_eq_zero
  intro i hi
  rw [coeff_beyond]
  split_ifs with h
  · simp
  · have hh : coeff (u+v+1-i) (K * beyond G v) = 0 := by
      rw [coeff_mul_range]
      apply Finset.sum_eq_zero
      intro j hj
      rw [coeff_beyond, ite_eq_left (by omega), mul_zero]
    rw [hh, mul_zero]

private theorem coeff_rectangle (K F G : PowerSeries ℝ) (u v : ℕ)
    (hK : ∀ n > 0, coeff n K = 1) :
    coeff (u+v+1) (through F u * (through G v * K)) =
      (∑ i ∈ Finset.range (u+1), coeff i F) *
        (∑ j ∈ Finset.range (v+1), coeff j G) := by
  rw [coeff_mul_range, Finset.sum_mul]
  let term (i : ℕ) := coeff i (through F u) * coeff (u+v+1-i) (through G v * K)
  have ho : (∑ i ∈ Finset.range (u+1), term i) =
      ∑ i ∈ Finset.range (u+v+1+1), term i := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hnot
    have hn : u < i := by
      rw [Finset.mem_range] at hnot
      omega
    simp [term, ite_eq_right (by omega : ¬ i ≤ u)]
  change (∑ i ∈ Finset.range (u+v+1+1), term i) = _
  rw [← ho]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [term, coeff_through, ite_eq_left (by omega : i ≤ u)]
  congr 1
  rw [coeff_mul_range]
  let inner (j : ℕ) := coeff j (through G v) * coeff (u+v+1-i-j) K
  have hj : (∑ j ∈ Finset.range (v+1), inner j) =
      ∑ j ∈ Finset.range (u+v+1-i+1), inner j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hnot
    have hh : ¬j ≤ v := by
      rw [Finset.mem_range] at hnot
      omega
    simp [inner, hh]
  change (∑ j ∈ Finset.range (u+v+1-i+1), inner j) = _
  rw [← hj]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp [inner, ite_eq_left (by omega : j ≤ v), hK _ (by omega : 0 < u+v+1-i-j)]

/-- The two tail signs and the zero rectangle sum control the double tilt. -/
theorem centre_rectangle (K A B : PowerSeries ℝ) (t : ℝ) (u v : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hK : ∀ n > 0, coeff n K = 1)
    (ha : ∀ i > u, coeff i A ≤ 0) (hb : ∀ j > v, coeff j B ≤ 0)
    (hga : ∀ i ≤ u, 0 ≤ coeff i (tiltFactor t + K * A))
    (hgb : ∀ j ≤ v, 0 ≤ coeff j (tiltFactor t + K * B))
    (hzero : (∑ j ∈ Finset.range (v+1), coeff j B) = 0) :
    coeff (u+v+1) (tiltFactor t * A + tiltFactor t * B + K * A * B) ≤ 0 := by
  set D := tiltFactor t
  have hident : D*A + D*B + K*A*B =
      beyond A u * (D + K*B) + beyond B v * (D + K*A) -
        beyond A u * (K * beyond B v) + D * through A u + D * through B v +
        through A u * (through B v * K) := by
    unfold beyond
    ring
  have hcutA : coeff (u+v+1) (D * through A u) = 0 := by
    dsimp [D]
    rw [coeff_tilt_succ, coeff_through, coeff_through,
      ite_eq_right (by omega : ¬u+v+1 ≤ u), ite_eq_right (by omega : ¬u+v ≤ u), mul_zero, sub_zero]
  have hcutB : coeff (u+v+1) (D * through B v) = 0 := by
    dsimp [D]
    rw [coeff_tilt_succ, coeff_through, coeff_through,
      ite_eq_right (by omega : ¬u+v+1 ≤ v), ite_eq_right (by omega : ¬u+v ≤ v), mul_zero, sub_zero]
  rw [hident]
  simp only [map_add, map_sub, hcutA, hcutB, coeff_two_tails_zero, coeff_rectangle K A B u v hK,
    hzero, mul_zero, add_zero, sub_zero]
  exact add_nonpos (coeff_tail_mul_nonpos ha hgb) (by
    rw [add_comm u v]
    exact coeff_tail_mul_nonpos hb hga)

end Vatter
