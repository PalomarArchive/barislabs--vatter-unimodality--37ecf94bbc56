module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Exact tensor-product Bernstein certificates for rational polynomials on the unit square. -/

@[expose] public section


namespace VatterSigns

open scoped BigOperators

/-- A rational monomial with its two exponents. -/
abbrev Term := ℕ × ℕ × ℚ

def evaluate (p : List Term) (x y : ℝ) : ℝ :=
  (p.map fun (i, j, a) => (a : ℝ) * x ^ i * y ^ j).sum

/-- Binomial contribution to the unnormalised Bernstein coefficient. -/
def axis (m i r : ℕ) : ℕ :=
  if i ≤ r then (m - i).choose (r - i) else 0

def coefficient (p : List Term) (m n r s : ℕ) : ℚ :=
  (p.map fun (i, j, a) => a * axis m i r * axis n j s).sum

def certificate (p : List Term) (m n : ℕ) : Bool :=
  (p.all fun (i, j, _) => decide (i ≤ m ∧ j ≤ n)) &&
    ((List.range (m + 1)).all fun r => (List.range (n + 1)).all fun s =>
      decide (0 ≤ coefficient p m n r s))

private theorem axis_expand {i m : ℕ} (hm : i ≤ m) (x : ℝ) :
    x ^ i = ∑ r ∈ Finset.range (m + 1), (axis m i r : ℝ) * x ^ r * (1 - x) ^ (m - r) := by
  conv_rhs => rw [show m + 1 = i + (m - i + 1) by omega, Finset.sum_range_add]
  rw [show (∑ r ∈ Finset.range i, (axis m i r : ℝ) * x ^ r * (1 - x) ^ (m - r)) = 0 by
    apply Finset.sum_eq_zero
    intro r hr
    simp [axis, Nat.not_le.mpr (Finset.mem_range.mp hr)]]
  rw [zero_add]
  calc
    x ^ i = x ^ i * (x + (1 - x)) ^ (m - i) := by simp
    _ = ∑ r ∈ Finset.range (m - i + 1),
          (axis m i (i + r) : ℝ) * x ^ (i + r) * (1 - x) ^ (m - (i + r)) := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have h : m - (i + r) = m - i - r := by omega
      simp only [axis, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, h, pow_add]
      ring

private theorem evaluate_expand (p : List Term) (m n : ℕ) (x y : ℝ)
    (bounds : ∀ a ∈ p, a.1 ≤ m ∧ a.2.1 ≤ n) :
    evaluate p x y = ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (n + 1),
      (coefficient p m n r s : ℝ) * x ^ r * (1 - x) ^ (m - r) *
        y ^ s * (1 - y) ^ (n - s) := by
  induction p with
  | nil => simp [evaluate, coefficient]
  | cons a p ih =>
    obtain ⟨i, j, a⟩ := a
    have hij := bounds (i, j, a) (by simp)
    have htail : ∀ q ∈ p, q.1 ≤ m ∧ q.2.1 ≤ n := by
      intro q hq
      exact bounds q (by simp [hq])
    simp only [evaluate, List.map_cons, List.sum_cons] at *
    simp only [coefficient, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast, add_mul, Finset.sum_add_distrib]
    rw [ih htail]
    congr 1
    rw [axis_expand hij.1 x, axis_expand hij.2 y]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    ring

/-- Nonnegative rational Bernstein coefficients certify a sign on the closed unit square. -/
theorem nonneg_of_certificate {p : List Term} {m n : ℕ} (ok : certificate p m n = true)
    {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ evaluate p x y := by
  unfold certificate at ok
  have hb := Bool.and_eq_true_iff.mp ok
  have bounds : ∀ a ∈ p, a.1 ≤ m ∧ a.2.1 ≤ n := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp hb.1 a ha)
  rw [evaluate_expand p m n x y bounds]
  refine Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs => ?_
  have hcr := List.all_eq_true.mp hb.2 r (List.mem_range.mpr (Finset.mem_range.mp hr))
  have hcs := List.all_eq_true.mp hcr s (List.mem_range.mpr (Finset.mem_range.mp hs))
  have hc : (0 : ℝ) ≤ (coefficient p m n r s : ℝ) := by
    exact_mod_cast (of_decide_eq_true hcs : 0 ≤ coefficient p m n r s)
  have hx : 0 ≤ 1 - x := sub_nonneg.mpr hx₁
  have hy : 0 ≤ 1 - y := sub_nonneg.mpr hy₁
  positivity

#print axioms nonneg_of_certificate

end VatterSigns
