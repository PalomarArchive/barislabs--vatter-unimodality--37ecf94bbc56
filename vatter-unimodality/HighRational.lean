module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Rational comparisons for the large-witness range in Section 8.1. -/

@[expose] public section


namespace VatterHigh

noncomputable section

/-- The factor K in the rational comparison. -/
def rateDen (M : ℕ) (s a : ℝ) : ℝ := s ^ M - M / a

def rateExcess (M : ℕ) (s : ℝ) : ℝ := (2 - s) * s ^ M - 1

def comparisonRate (M : ℕ) (s a : ℝ) : ℝ :=
  s + max 0 (rateExcess M s) / rateDen M s a

private theorem bernoulli_ratio {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (M : ℕ) :
    1 - (a - s) * (M / a) ≤ (s / a) ^ M := by
  have he : 1 - (a - s) * (M / a) = 1 + M * (s / a - 1) := by
    field_simp [ha.ne']
    ring
  rw [he]
  exact one_add_mul_sub_le_pow ((by norm_num : (-1 : ℝ) ≤ 0).trans
    (div_nonneg hs ha.le)) M

/-- The comparison rate is above both bases and obeys the required power bound. -/
theorem comparisonRate_spec {M : ℕ} {a s : ℝ}
    (hs : 1 < s) (ha : 0 < a) (haM : 1 < (2 - a) * a ^ M)
    (hK : 0 < rateDen M s a) :
    let q := comparisonRate M s a
    s ≤ q ∧ a ≤ q ∧ (2 - q) * q ^ M ≤ 1 := by
  dsimp only
  let K := rateDen M s a
  let Δ := rateExcess M s
  let q := comparisonRate M s a
  have hq : s ≤ q := le_add_of_nonneg_right (div_nonneg (le_max_left 0 Δ) hK.le)
  have eqΔ : (q - s) * K = max 0 Δ := by
    change (s + max 0 Δ / K - s) * K = max 0 Δ
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hK.ne']
  have hqa : a ≤ q := by
    have hscale : (s / a) ^ M < (2 - a) * s ^ M := by
      rw [div_pow, div_lt_iff₀ (pow_pos ha M), mul_right_comm]
      simpa only [one_mul] using mul_lt_mul_of_pos_right haM (pow_pos (by linarith : 0 < s) M)
    have hΔ : (a - s) * K ≤ Δ := by
      have hBern := bernoulli_ratio (show 0 ≤ s by linarith) ha M
      unfold K Δ rateDen rateExcess
      nlinarith only [hscale, hBern]
    have hmax := hΔ.trans (le_max_right 0 Δ)
    rw [← eqΔ] at hmax
    linarith only [(mul_le_mul_iff_of_pos_right hK).mp hmax]
  have hqp : 0 < q := by linarith
  have haux : (2 - q) * s ^ M ≤ (s / q) ^ M := by
    have hc : (M : ℝ) / q ≤ M / a :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg M) ha hqa
    calc
      (2 - q) * s ^ M = 1 + Δ - (q - s) * s ^ M := by dsimp [Δ, rateExcess]; ring
      _ ≤ 1 + (q - s) * K - (q - s) * s ^ M := by
        rw [eqΔ]
        exact sub_le_sub_right (add_le_add le_rfl (le_max_right 0 Δ)) _
      _ = 1 - (q - s) * (M / a) := by dsimp [K, rateDen]; ring
      _ ≤ 1 - (q - s) * (M / q) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hq)) 1
      _ ≤ _ := bernoulli_ratio (by linarith) hqp M
  rw [div_pow, le_div_iff₀ (pow_pos hqp M)] at haux
  refine ⟨hq, hqa, (mul_le_mul_iff_of_pos_right (pow_pos (by linarith : 0 < s) M)).mp ?_⟩
  convert haux using 1 <;> ring

/-- The comparison rate contributes at most B/K when the gain dominates the excess. -/
theorem comparisonRate_cost {M : ℕ} {a s B C : ℝ} (hK : 0 < rateDen M s a)
    (hB : 0 ≤ B) (hBC : rateExcess M s * C ≤ B) :
    (comparisonRate M s a - s) * C ≤ B / rateDen M s a := by
  apply (le_div_iff₀ hK).mpr
  rw [mul_right_comm, comparisonRate, add_sub_cancel_left, div_mul_cancel₀ _ hK.ne']
  rcases le_total (rateExcess M s) 0 with h | h
  · simpa [max_eq_left h] using hB
  · simpa [max_eq_right h] using hBC

theorem rateDen_lower {m M : ℕ} {s s₀ a : ℝ} (hm : 3 ≤ m) (hmM : m ≤ M)
    (hs₀ : (3 / 2 : ℝ) ≤ s₀) (hs : s₀ ≤ s) (ha : 1 ≤ a) :
    rateDen m s₀ a ≤ rateDen M s a := by
  have hsa : (3 / 2 : ℝ) ≤ s := hs₀.trans hs
  have hsp : 0 ≤ s := by linarith
  have ha0 : 0 < a := by linarith
  have hbase : rateDen m s₀ a ≤ rateDen m s a :=
    sub_le_sub_right (pow_le_pow_left₀ (by linarith) hs m) _
  apply hbase.trans
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmM
  induction k with
  | zero => simp
  | succ k ih =>
      have hp : (3 / 2 : ℝ) ^ 3 ≤ s ^ (m + k) :=
        (pow_le_pow_left₀ (by norm_num) hsa 3).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      have ht : 1 / a ≤ (1 : ℝ) := (div_le_iff₀ ha0).mpr (by linarith)
      have hd : 1 ≤ s ^ (m + k) * (s - 1) := by
        calc
          (1 : ℝ) ≤ (3 / 2 : ℝ) ^ 3 * (1 / 2) := by norm_num
          _ ≤ _ := mul_le_mul hp (by linarith) (by norm_num) (pow_nonneg hsp _)
      refine (ih (by omega)).trans ?_
      unfold rateDen
      rw [Nat.add_succ, pow_succ, Nat.cast_succ, add_div]
      linarith only [hd, ht]

/-- Short-interval factorisation connecting the two exact endpoints. -/
theorem short_interval {s : ℝ} (hs₀ : (73 / 40 : ℝ) ≤ s) (hs₁ : s ≤ 943 / 500) :
    1 / 6 ≤ (s - 5 / 3) * (2 - s) * s ^ 3 := by
  let u : ℝ := 73 / 40
  let v : ℝ := 943 / 500
  let x := s - u
  let f := fun t : ℝ => (t - 5 / 3) * (2 - t) * t ^ 3
  have hu : 1 / 6 ≤ f u := by norm_num [f, u]
  have hv : 1 / 6 ≤ f v := by norm_num [f, v]
  have hh : 0 < v - u := by norm_num [u, v]
  have hvs : 0 ≤ v - s := sub_nonneg.mpr hs₁
  have hsu : 0 ≤ x := sub_nonneg.mpr hs₀
  have hpoly : 0 ≤ x * (v - s) * (3191470803 / 500000000 +
      2552399 / 250000 * x + 8279 / 1500 * x ^ 2 + x ^ 3) := by positivity
  have he : f s = ((v - s) * f u + (s - u) * f v) / (v - u) +
      x * (v - s) * (3191470803/500000000 + 2552399/250000*x + 8279/1500*x^2 + x^3) := by
    dsimp [f, u, v, x]
    ring
  change 1 / 6 ≤ f s
  rw [he]
  apply le_add_of_le_of_nonneg _ hpoly
  apply (le_div_iff₀ hh).mpr
  linarith only [mul_le_mul_of_nonneg_left hu hvs, mul_le_mul_of_nonneg_left hv hsu]

end

end VatterHigh

#print axioms VatterHigh.comparisonRate_spec
#print axioms VatterHigh.comparisonRate_cost

#print axioms VatterHigh.rateDen_lower
#print axioms VatterHigh.short_interval

