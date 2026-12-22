module

public import FallLocal
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The window properties of a losing filtered vector

The interval-convolution formula makes it possible to pay a unique loss
with its adjacent coefficients, even for an arbitrary maximum.
-/

@[expose] public section


namespace Vatter

open PowerSeries

noncomputable def prevCoeff (F : PowerSeries ℝ) (n d : ℕ) : ℝ :=
  if d ≤ n then coeff (n-d) F else 0

theorem coeff_interval_window (M : ℕ) (F : PowerSeries ℝ) (n : ℕ) :
    coeff n (intervalSeries M * F) =
      ∑ i ∈ Finset.Icc (n+1-M) n, coeff i F := by
  rw [mul_comm, coeff_mul_range]
  simp only [coeff_intervalSeries, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

theorem coeff_interval_three (F : PowerSeries ℝ) (n : ℕ) :
    coeff n (intervalSeries 3 * F) = prevCoeff F n 0 + prevCoeff F n 1 + prevCoeff F n 2 := by
  have hX : coeff n (X*F) = prevCoeff F n 1 := by
    simpa only [pow_one, prevCoeff] using coeff_X_pow_mul' F 1 n
  rw [show intervalSeries 3 = 1+X+X^2 by simp [intervalSeries, Finset.sum_range_succ],
    add_mul, add_mul, one_mul, map_add, map_add, hX, coeff_X_pow_mul']
  simp [prevCoeff]

/-- The checks used on a possibly losing filtered vector. -/
structure FallShape (F : PowerSeries ℝ) (w s : ℕ) : Prop where
  loss_ge_two : 2 ≤ s
  loss_after : w ≤ s+1
  nonneg_except : ∀ i, i ≠ s → 0 ≤ coeff i F
  window_three : FallNonneg (intervalSeries 3 * F)
  adjacent_pay : 2 ≤ w → -coeff s F ≤ coeff (s-1) F + coeff s F + coeff (s+1) F
  three_dom : ∀ n ≥ 3, coeff n F ≤ coeff (n-1) F + coeff (n-2) F + coeff (n-3) F +
    if w = 2 ∧ n = 4 then 1 else 0

private theorem prev_vectorSeries (v : List ℤ) (n d : ℕ) :
    prevCoeff (vectorSeries v) n d = (vectorWindow v n d : ℝ) := by
  unfold prevCoeff vectorWindow
  split_ifs <;> simp

private theorem shape_of_vector {v : List ℤ} {w s : ℕ} (h2 : 2 ≤ s) (hws : w ≤ s+1)
    (hneg : vectorEntry v s < 0) (hn : ∀ i, i ≠ s → 0 ≤ vectorEntry v i)
    (ht : ∀ n, VectorTests (vectorWindow v n) n (if w = 2 ∧ n = 4 then 1 else 0) (2 ≤ w)) :
    FallShape (vectorSeries v) w s := by
  refine ⟨h2, hws, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [coeff_vectorSeries]
    exact_mod_cast hn i hi
  · intro n
    rw [coeff_interval_three, prev_vectorSeries, prev_vectorSeries, prev_vectorSeries]
    exact_mod_cast (ht n).1
  · intro hw
    simp only [coeff_vectorSeries]
    have hz : vectorWindow v (s+1) 1 = vectorEntry v s := by simp [vectorWindow]
    have hneg' : vectorWindow v (s+1) 1 < 0 := hz.symm ▸ hneg
    have h := (ht (s+1)).2.1 hw hneg'
    rw [hz] at h
    simp only [vectorWindow, ite_eq_left (by omega : (0 : ℕ) ≤ s+1),
      ite_eq_left (by omega : (2 : ℕ) ≤ s+1), Nat.sub_zero, show s+1-2 = s-1 by omega] at h
    have hh : -vectorEntry v s ≤ vectorEntry v (s-1) +
        vectorEntry v s + vectorEntry v (s+1) := by omega
    exact_mod_cast hh
  · intro n hn'
    simp only [coeff_vectorSeries]
    have h := (ht n).2.2 hn'
    simp only [vectorWindow, ite_eq_left (by omega : (0 : ℕ) ≤ n), Nat.sub_zero,
      ite_eq_left (by omega : (1 : ℕ) ≤ n), ite_eq_left (by omega : (2 : ℕ) ≤ n),
      ite_eq_left (by omega : (3 : ℕ) ≤ n)] at h
    by_cases hx : w = 2 ∧ n = 4
    · rw [ite_eq_left hx] at h ⊢
      exact_mod_cast h
    · rw [ite_eq_right hx] at h ⊢
      exact_mod_cast h

theorem FallRow.shape (row : FallRow) :
    FallShape (fallSeries (gapHost row.gaps)) (gapHost row.gaps).sum row.loss := by
  rw [row.filtered_eq]
  refine shape_of_vector row.loss_bound.1 row.loss_bound.2
    ((row.vector_losing _).mpr rfl) ?_ ?_
  · intro i hi
    exact le_of_not_gt fun h => hi ((row.vector_losing _).mp h)
  · intro n
    have h := row.tests n
    unfold VectorTests at h ⊢
    refine ⟨h.1, fun _ => h.2.1 trivial, ?_⟩
    intro hn
    exact (h.2.2 hn).trans (add_le_add_right (by split_ifs <;> norm_num) _)

theorem constant_shape {H : Word} (h : ConstantProfile H) (hw : 0 < H.sum) :
    FallShape (fallSeries H) H.sum (H.sum+1) := by
  let k := H.sum-1
  have hk : H.sum = k+1 := by dsimp [k]; omega
  rw [constant_filtered k h hk, hk]
  let p : List ℤ := [2,0] ++ List.replicate k 1
  have hp : p.length = k+1+1 := by simp [p]
  change FallShape (vectorSeries (p++[-1,1])) (k+1) (k+1+1)
  have he : ∀ x ∈ p, 0 ≤ x := by
    intro x hx
    simp [p] at hx
    omega
  refine shape_of_vector (by omega) (by omega) ?_ ?_ ?_
  · rw [← hp]
    exact vector_neg_at p [1] (-1) (by decide)
  · intro i hi
    rw [← hp] at hi
    exact vector_nonneg_except p [1] (-1) he (by decide) i hi
  · intro n
    have ht := constant_vector_tests k n
    have hpen : (k+1 = 2 ∧ n = 4) ↔ (k = 1 ∧ n = 4) := by omega
    have hpay : 2 ≤ k+1 ↔ 1 ≤ k := by omega
    simp only [hpen, hpay]
    exact ht

theorem coeff_interval_window_subset (F : PowerSeries ℝ) {M n l u : ℕ}
    (hl : n+1-M ≤ l) (hu : u ≤ n)
    (hpos : ∀ i ∈ Finset.Icc (n+1-M) n, i ∉ Finset.Icc l u → 0 ≤ coeff i F) :
    (∑ i ∈ Finset.Icc l u, coeff i F) ≤ coeff n (intervalSeries M * F) := by
  rw [coeff_interval_window]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ hpos
  intro i hi
  have hh := Finset.mem_Icc.mp hi
  exact Finset.mem_Icc.mpr ⟨hl.trans hh.1, hh.2.trans hu⟩

theorem FallShape.long_windows {F : PowerSeries ℝ} {w s : ℕ}
    (h : FallShape F w s) {M : ℕ} (hM : 3 ≤ M) :
    FallNonneg (intervalSeries M * F) := by
  intro n
  by_cases hs : s ∈ Finset.Icc (n+1-M) n
  · have hsn := Finset.mem_Icc.mp hs
    let l := min s (n-2)
    have hn : 2 ≤ n := h.loss_ge_two.trans hsn.2
    have hlo : n+1-M ≤ l := by dsimp [l]; omega
    have hlv : l+2 ≤ n := by dsimp [l]; omega
    have hls : s ∈ Finset.Icc l (l+2) := Finset.mem_Icc.mpr (by dsimp [l]; omega)
    have hh : 0 ≤ ∑ i ∈ Finset.Icc l (l+2), coeff i F := by
      have hzero := h.window_three (l+2)
      rw [coeff_interval_window, show l+2+1-3 = l by omega] at hzero
      exact hzero
    exact hh.trans (coeff_interval_window_subset F hlo hlv (by
      intro i _ hi
      exact h.nonneg_except i fun he => hi (he.symm ▸ hls)))
  · rw [coeff_interval_window]
    exact Finset.sum_nonneg fun i hi => h.nonneg_except i fun he => hs (he ▸ hi)

end Vatter
