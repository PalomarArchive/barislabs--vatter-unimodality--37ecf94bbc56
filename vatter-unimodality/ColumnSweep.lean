module

public import EarlyCentre

/-! Moving windows and comparisons of the positive and negative column parts. -/

@[expose] public section


namespace Vatter

/-- Sum of the `M` entries immediately before `i`. -/
def backwardWindow (A : ℕ → ℝ) (M i : ℕ) : ℝ :=
  ∑ d ∈ Finset.range M, A (i - (d + 1))

theorem backwardWindow_step (A : ℕ → ℝ) {M i : ℕ} (hi : M ≤ i) :
    backwardWindow A M (i + 1) = backwardWindow A M i + A i - A (i - M) := by
  induction M with
  | zero => simp [backwardWindow]
  | succ M ih =>
      simp only [backwardWindow, Finset.sum_range_succ] at ih ⊢
      rw [ih (by omega), show i + 1 - (M + 1) = i - M by omega]
      ring

theorem nonpos_after_of_step {A : ℕ → ℝ} (hstep : ∀ j ≥ 2, A j ≤ 0 → A (j + 1) ≤ 0)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hn : A i ≤ 0) : A j ≤ 0 := by
  induction hij with
  | refl => exact hn
  | @step n hin hprev => exact hstep n (hi.trans hin) hprev

theorem backwardWindow_incoming_nonpos {A : ℕ → ℝ} {M i : ℕ} (hM : 2 ≤ M) (hi : M < i)
    (hfirst : 0 ≤ A 1) (hstep : ∀ j ≥ 2, A j ≤ 0 → A (j + 1) ≤ 0)
    (hn : backwardWindow A M i ≤ 0) : A i ≤ 0 := by
  by_contra! hpos
  have hprev (j : ℕ) (hj : 2 ≤ j) (hji : j ≤ i) : 0 < A j := by
    by_contra! hh
    exact hpos.not_ge (nonpos_after_of_step hstep hj hji hh)
  have hs : A (i - 1) ≤ backwardWindow A M i := by
    unfold backwardWindow
    exact Finset.single_le_sum (f := fun d => A (i - (d + 1))) (fun d hd => by
      have h := Finset.mem_range.mp hd
      by_cases he : i - (d + 1) = 1
      · rwa [he]
      · exact (hprev _ (by omega) (by omega)).le) (a := 0) (Finset.mem_range.mpr (by omega))
  exact (hprev (i - 1) (by omega) (by omega)).not_ge (hs.trans hn)

theorem backwardWindow_nonpos_step {A : ℕ → ℝ} {M i : ℕ} (hM : 2 ≤ M) (hi : M < i)
    (hfirst : 0 ≤ A 1) (hstep : ∀ j ≥ 2, A j ≤ 0 → A (j + 1) ≤ 0)
    (hn : backwardWindow A M i ≤ 0) : backwardWindow A M (i + 1) ≤ 0 := by
  have hnew := backwardWindow_incoming_nonpos hM hi hfirst hstep hn
  by_cases hout : 0 ≤ A (i - M)
  · rw [backwardWindow_step A hi.le]
    linarith only [hn, hnew, hout]
  · have hnot : i - M ≠ 1 := by
      intro he
      exact hout (he ▸ hfirst)
    unfold backwardWindow
    apply Finset.sum_nonpos
    intro d hd
    have h := Finset.mem_range.mp hd
    exact nonpos_after_of_step hstep (by omega : 2 ≤ i - M) (by omega) (le_of_not_ge hout)

private theorem signed_parts (x : ℝ) : max 0 x - max 0 (-x) = x := by
  rw [max_comm 0 x, max_comm 0 (-x)]
  exact posPart_sub_negPart x

/-- If positive parts shift right and negative magnitudes persist, the sum cannot rise. -/
theorem column_sum_le_of_parts {M : ℕ} {old new : ℕ → ℝ} (hM : 0 < M)
    (hfirst : new 0 ≤ 0)
    (hpos : ∀ d, d + 1 < M → max 0 (new (d + 1)) ≤ max 0 (old d))
    (hneg : (∑ d ∈ Finset.range M, max 0 (-old d)) ≤ ∑ d ∈ Finset.range M, max 0 (-new d)) :
    (∑ d ∈ Finset.range M, new d) ≤ ∑ d ∈ Finset.range M, old d := by
  have hpsum : (∑ d ∈ Finset.range M, max 0 (new d)) ≤ ∑ d ∈ Finset.range M, max 0 (old d) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [Finset.sum_range_succ', Finset.sum_range_succ, max_eq_left hfirst, add_zero]
    exact (Finset.sum_le_sum (fun j hj => hpos j (by have := Finset.mem_range.mp hj; omega))).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  have hs (f : ℕ → ℝ) : (∑ d ∈ Finset.range M, f d) =
      (∑ d ∈ Finset.range M, max 0 (f d)) - ∑ d ∈ Finset.range M, max 0 (-f d) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (signed_parts (f j)).symm
  rw [hs new, hs old]
  exact sub_le_sub hpsum hneg

/-- A final aligned block preserves all negative magnitude except its last, nonnegative entry. -/
theorem column_neg_sum_of_block {M q : ℕ} {old new : ℕ → ℝ} (hq : q ≤ M)
    (hpersist : ∀ d < q, old d ≤ 0 → new d ≤ old d)
    (halign : ∀ d, q ≤ d → d + 1 < M → new (d + 1) = old d)
    (hout : q < M → 0 ≤ old (M - 1)) :
    (∑ d ∈ Finset.range M, max 0 (-old d)) ≤ ∑ d ∈ Finset.range M, max 0 (-new d) := by
  have hprefix (d : ℕ) (hd : d < q) : max 0 (-old d) ≤ max 0 (-new d) := by
    by_cases h : old d ≤ 0
    · exact max_le_max_left _ (neg_le_neg (hpersist d hd h))
    · rw [max_eq_left (neg_nonpos.mpr (le_of_not_ge h))]
      exact le_max_left _ _
  obtain rfl | hq' := eq_or_lt_of_le hq
  · exact Finset.sum_le_sum fun d hd => hprefix d (Finset.mem_range.mp hd)
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show q + 1 ≤ M by omega)
    have he : M = q + (s + 1) := by omega
    rw [he, Finset.sum_range_add (fun d => max 0 (-old d)) q (s + 1),
      Finset.sum_range_add (fun d => max 0 (-new d)) q (s + 1)]
    apply add_le_add
    · exact Finset.sum_le_sum fun d hd => hprefix d (Finset.mem_range.mp hd)
    · rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hx : max 0 (-old (q + s)) = 0 := by
        rw [show q + s = M - 1 by omega, max_eq_left (neg_nonpos.mpr (hout hq'))]
      rw [hx, add_zero]
      apply le_trans _ (le_add_of_nonneg_right (le_max_left _ _))
      apply Finset.sum_le_sum
      intro d hd
      rw [show q + (d + 1) = (q + d) + 1 by omega,
        halign (q + d) (by omega) (by have := Finset.mem_range.mp hd; omega)]

end Vatter
