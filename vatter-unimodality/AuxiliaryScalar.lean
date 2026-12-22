module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.NormNum

/-! The bounded integer arithmetic for the single rank beyond the actual maximum. -/

@[expose] public section

namespace Vatter

private def auxCutDen (M : ℕ) : ℕ := if M = 3 then 50 else 40
private def auxCutNum (M : ℕ) : ℕ := if M = 3 then 39 else 33
private def auxScale (M A : ℕ) : ℕ := A * (M - 1) + 1
private def auxUpper (A B : ℕ) : ℕ := (A + B) * B / A

private def auxGuard (M A B : ℕ) : Bool :=
  decide (3 ≤ M ∧ 4 ≤ A ∧ A ≤ 2^M ∧ 1 ≤ B ∧ B ≤ A ∧
    B * (M - 1) * auxCutDen M ≤ auxCutNum M * auxScale M A ∧
    (2 * M - 1) * B < M * auxUpper A B ∧
    (auxScale M A + B * (M - 1)) * B < auxScale M A * auxUpper A B)

/-- Only the five listed triples survive the three scalar comparisons. -/
private theorem aux_small_cases :
    ∀ (M : Fin 6) (A B : Fin 33), auxGuard M A B = true →
      ((M : ℕ) = 3 ∧ (A : ℕ) = 5 ∧ (B : ℕ) = 4) ∨
      ((M : ℕ) = 3 ∧ (A : ℕ) = 6 ∧ (B : ℕ) = 5) ∨
      ((M : ℕ) = 4 ∧ (A : ℕ) = 6 ∧ (B : ℕ) = 5) ∨
      ((M : ℕ) = 4 ∧ (A : ℕ) = 7 ∧ (B : ℕ) = 6) ∨
      ((M : ℕ) = 5 ∧ (A : ℕ) = 32 ∧ (B : ℕ) = 26) := by
  decide +kernel

/-- The five scalar cases are incompatible with the uncapped coefficient bounds. -/
theorem auxiliary_scalar_int {M m A B C D : ℕ}
    (hM : 3 ≤ M) (hM₅ : M ≤ 5) (hm : m ≤ M)
    (hA : 4 ≤ A) (hAm : A ≤ 2^m) (hB : 1 ≤ B) (hBA : B ≤ A)
    (hC : A * C ≤ (A + B) * B)
    (hcut : B * (M - 1) * (if M = 3 then 50 else 40) ≤
      (if M = 3 then 39 else 33) * (A * (M - 1) + 1))
    (hstrict : (2 * M - 1) * B < M * C)
    (hfloor : (A * (M - 1) + 1 + B * (M - 1)) * B < (A * (M - 1) + 1) * C)
    (hBD : B + 1 ≤ 2 * D) (hDA : 2 * D ≤ A) (hCD : C * D ≤ (B + 1)^2)
    (hlo : 3 ≤ m → D + 4 ≤ A) (hhi : A ≤ D + 2^(m - 1)) : False := by
  have hAM := hAm.trans (Nat.pow_le_pow_right (by decide) hm)
  have hA32 := hAM.trans (Nat.pow_le_pow_right (by decide) hM₅)
  have hU : C ≤ auxUpper A B := by
    unfold auxUpper
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by simpa only [mul_comm C A] using hC)
  have hguard : auxGuard M A B = true := decide_eq_true
    ⟨hM, hA, hAM, hB, hBA, hcut, hstrict.trans_le (Nat.mul_le_mul_left _ hU),
      hfloor.trans_le (Nat.mul_le_mul_left _ hU)⟩
  have hm₃ (h : 4 < A) : 3 ≤ m := by
    by_contra! hh
    have := hAm.trans (Nat.pow_le_pow_right (by decide) (show m ≤ 2 by omega))
    norm_num at this
    omega
  have hcases := aux_small_cases ⟨M, by omega⟩ ⟨A, by omega⟩ ⟨B, by omega⟩ hguard
  rcases hcases with h | h | h | h | h
  all_goals obtain ⟨hM', hA', hB'⟩ := h
  all_goals change M = _ at hM'; change A = _ at hA'; change B = _ at hB'
  all_goals subst M A B
  all_goals norm_num at hBD hDA
  · omega
  · have := hlo (hm₃ (by decide)); omega
  · have := hlo (hm₃ (by decide)); omega
  · omega
  · have hD : 16 ≤ D := by
      have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show m - 1 ≤ 4 by omega)
      norm_num at hpow
      omega
    have hC47 : 47 ≤ C := by norm_num at hstrict; omega
    have hh := (Nat.mul_le_mul hC47 hD).trans hCD
    norm_num at hh

end Vatter
