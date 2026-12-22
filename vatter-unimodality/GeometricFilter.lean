module

public import CentreRectangle
public import SignFormulas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real

/-! The geometric factor and corrected tests for Section 3. -/

@[expose] public section


namespace Vatter

open PowerSeries

noncomputable section

/-- The formal geometric series with coefficients `b ^ n`. -/
def geomSeries (b : ℝ) : PowerSeries ℝ := mk fun n => b ^ n

/-- The formal factor `(1 - l X) / (1 - b X)`. -/
def smoothFactor (b l : ℝ) : PowerSeries ℝ := tiltFactor l * geomSeries b

/-- Filter an optional host, adding the constant correction even to an absent host. -/
def filteredSeries (b l γ : ℝ) (W : Option Word) : PowerSeries ℝ :=
  smoothFactor b l * (optionSeries W + C γ)

def filteredCoeff (b l γ : ℝ) (W : Option Word) (i : ℕ) : ℝ :=
  coeff i (filteredSeries b l γ W)

def pathRate (b : ℝ) : ℝ := 1 + VatterSigns.path b

def pathDelta (b : ℝ) : ℝ := pathRate b - b

def pathCorrection (M : ℕ) (b : ℝ) : ℝ := b ^ M / (VatterSigns.bracket b M - b ^ M)

def pathCoeff (M : ℕ) (b : ℝ) (W : Option Word) (i : ℕ) : ℝ :=
  filteredCoeff b (pathRate b) (pathCorrection M b) W i

/-- The assertion (G), at fixed parameters. -/
def SmoothedOrder (b l γ : ℝ) (W : Option Word) : Prop :=
  ∀ i ≥ 2, filteredCoeff b l γ W i ≤ 0 → filteredCoeff b l γ W (i + 1) ≤ 0

/-- The following ordinary step is nonpositive when the current test is nonpositive. -/
def SmoothedPost (b l γ : ℝ) (W : Option Word) : Prop :=
  ∀ i ≥ 2, filteredCoeff b l γ W i ≤ 0 → profile W (i + 1) ≤ l * profile W i

/-- The manuscript's series `G`, before multiplication by the numerator of the filter. -/
def correctionSeries (M : ℕ) (b : ℝ) : PowerSeries ℝ :=
  geomSeries b * (1 - C (pathCorrection M b) * kernel M)

/-- The residual `J`, with the rate as a separate argument. -/
def filterResidual (M : ℕ) (b l : ℝ) : PowerSeries ℝ :=
  tiltFactor l * correctionSeries M b

@[simp] theorem coeff_geomSeries (b : ℝ) (n : ℕ) : coeff n (geomSeries b) = b ^ n :=
  coeff_mk _ _

@[simp] theorem geomSeries_zero : geomSeries 0 = 1 := by
  ext n
  cases n <;> simp

@[simp] theorem tilt_geomSeries (b : ℝ) : tiltFactor b * geomSeries b = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
      simp only [coeff_tilt_succ, coeff_geomSeries, coeff_one, Nat.succ_ne_zero, ite_false]
      rw [pow_succ]
      ring

@[simp] theorem smoothFactor_zero_pole (l : ℝ) : smoothFactor 0 l = tiltFactor l := by
  simp [smoothFactor]

theorem tilt_smoothFactor (b l : ℝ) : tiltFactor b * smoothFactor b l = tiltFactor l := by
  rw [smoothFactor, mul_left_comm, tilt_geomSeries, mul_one]

@[simp] theorem coeff_smooth_zero (b l : ℝ) : coeff 0 (smoothFactor b l) = 1 := by
  simp [smoothFactor]

@[simp] theorem coeff_smooth_succ (b l : ℝ) (n : ℕ) :
    coeff (n + 1) (smoothFactor b l) = (b - l) * b ^ n := by
  simp [smoothFactor, pow_succ]
  ring

theorem tilt_filteredSeries (b l γ : ℝ) (W : Option Word) :
    tiltFactor b * filteredSeries b l γ W = tiltFactor l * (optionSeries W + C γ) := by
  rw [filteredSeries, ← mul_assoc, tilt_smoothFactor]

@[simp] theorem filteredCoeff_zero (b l γ : ℝ) (W : Option Word) :
    filteredCoeff b l γ W 0 = profile W 0 + γ := by
  have h := congrArg (coeff (R := ℝ) 0) (tilt_filteredSeries b l γ W)
  simpa only [coeff_tilt_zero, filteredCoeff, map_add, coeff_optionSeries, coeff_zero_C] using h

/-- The recurrence, with the extra degree-zero correction made explicit. -/
theorem filteredCoeff_succ_sub (b l γ : ℝ) (W : Option Word) (n : ℕ) :
    filteredCoeff b l γ W (n + 1) - b * filteredCoeff b l γ W n =
      profile W (n + 1) - l * (profile W n + if n = 0 then γ else 0) := by
  have h := congrArg (coeff (R := ℝ) (n + 1)) (tilt_filteredSeries b l γ W)
  simpa only [coeff_tilt_succ, filteredCoeff, map_add, coeff_optionSeries, coeff_succ_C,
    add_zero, coeff_C] using h

/-- From degree two the constant correction drops out of the recurrence. -/
theorem filteredCoeff_step (b l γ : ℝ) (W : Option Word) {n : ℕ} (hn : 0 < n) :
    filteredCoeff b l γ W (n + 1) = b * filteredCoeff b l γ W n +
      (profile W (n + 1) - l * profile W n) := by
  apply sub_eq_iff_eq_add'.mp
  simpa only [ite_eq_right hn.ne', add_zero] using filteredCoeff_succ_sub b l γ W n

theorem filteredCoeff_one (b l γ : ℝ) (W : Option Word) :
    filteredCoeff b l γ W 1 = profile W 1 - (l - b) * (profile W 0 + γ) := by
  have h := filteredCoeff_succ_sub b l γ W 0
  simp at h
  linarith

/-- Exact positive-degree coefficient in the manuscript's geometric-sum form. -/
theorem filteredCoeff_succ_sum (b l γ : ℝ) (W : Option Word) (n : ℕ) :
    filteredCoeff b l γ W (n + 1) = profile W (n + 1) - (l - b) *
      ((∑ j ∈ Finset.range (n + 1), b ^ (n - j) * profile W j) + b ^ n * γ) := by
  unfold filteredCoeff filteredSeries
  rw [mul_add, map_add, coeff_mul_C, mul_comm (smoothFactor b l) (optionSeries W),
    coeff_mul_range, Finset.sum_range_succ]
  simp only [coeff_optionSeries, Nat.sub_self, coeff_smooth_zero, mul_one, coeff_smooth_succ]
  have h : (∑ j ∈ Finset.range (n + 1), profile W j * coeff (n + 1 - j) (smoothFactor b l)) =
      (b - l) * ∑ j ∈ Finset.range (n + 1), b ^ (n - j) * profile W j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show n + 1 - j = (n - j) + 1 by have := Finset.mem_range.mp hj; omega,
      coeff_smooth_succ]
    ring
  rw [h]
  ring

/-- The coefficients are continuous along any continuous choice of all three parameters. -/
theorem continuous_filteredCoeff {S : Type*} [TopologicalSpace S] {b l γ : S → ℝ}
    (hb : Continuous b) (hl : Continuous l) (hγ : Continuous γ) (W : Option Word) (i : ℕ) :
    Continuous fun u => filteredCoeff (b u) (l u) (γ u) W i := by
  cases i with
  | zero =>
      simp only [filteredCoeff_zero]
      exact continuous_const.add hγ
  | succ i =>
      simp only [filteredCoeff_succ_sum]
      exact continuous_const.sub ((hl.sub hb).mul
        ((continuous_finsetSum _ fun j _ => (hb.pow (i - j)).mul continuous_const).add
          ((hb.pow i).mul hγ)))

end

end Vatter
