module

public import GainTruncation
public import Mathlib.Tactic.Ring

/-! Finite backward expansions and collection of the coefficients in (7.10). -/

@[expose] public section


namespace VatterExpansion

open Vatter VatterSigns

noncomputable section

/-- Pair the first M positive ranks with their scalar coefficients. -/
def dot (M : ℕ) (f A : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range M, f (r + 1) * A (r + 1)

theorem dot_add (M : ℕ) (f g A : ℕ → ℝ) :
    dot M (fun s => f s + g s) A = dot M f A + dot M g A := by
  simp only [dot, add_mul, Finset.sum_add_distrib]

theorem dot_mul (M : ℕ) (c : ℝ) (f A : ℕ → ℝ) :
    dot M (fun s => c * f s) A = c * dot M f A := by
  simp only [dot, mul_assoc, Finset.mul_sum]

private def spike (i s : ℕ) : ℝ := if s = i then 1 else 0

private theorem dot_spike {M i : ℕ} (hi : 1 ≤ i) (hM : i ≤ M) (A : ℕ → ℝ) :
    dot M (spike i) A = A i := by
  unfold dot
  rw [Finset.sum_eq_single (i - 1)]
  · simp [spike, show i - 1 + 1 = i by omega]
  · intro r hr hn
    simp [spike, show r + 1 ≠ i by omega]
  · intro hf
    exact (hf (Finset.mem_range.mpr (by omega))).elim

/-- The power and signed-window coefficient kernels. -/
def pK (l : ℝ) (i s : ℕ) : ℝ := if i ≤ s then l ^ (s - i) else 0

def dK (l : ℝ) (i s : ℕ) : ℝ := if i ≤ s then initialSequence l (s - i) else 0

private theorem initialStep (l : ℝ) (k : ℕ) :
    initialSequence l (k + 1) =
      initialSequence l k + (2 - l) * l ^ k := by
  induction k with
  | zero => simp [initialSequence]; ring
  | succ k ih =>
      conv_lhs => rw [initialSequence, ih]
      rw [initialSequence, pow_succ]
      ring

private theorem pK_step (l : ℝ) (i s : ℕ) :
    pK l i s = spike i s + l * pK l (i + 1) s := by
  rcases lt_trichotomy s i with h | rfl | h
  · simp [pK, spike, h.ne, show ¬i ≤ s by omega, show ¬i + 1 ≤ s by omega]
  · simp [pK, spike, show ¬s + 1 ≤ s by omega]
  · simp [pK, spike, h.ne', h.le, show i + 1 ≤ s by omega,
      show s - i = s - (i + 1) + 1 by omega, pow_succ, mul_comm]

private theorem dK_step (l : ℝ) (i s : ℕ) :
    dK l i s = -1 * spike i s + (dK l (i + 1) s + (2 - l) * pK l (i + 1) s) := by
  rcases lt_trichotomy s i with h | rfl | h
  · simp [dK, pK, spike, h.ne, show ¬i ≤ s by omega, show ¬i + 1 ≤ s by omega]
  · simp [dK, pK, spike, initialSequence, show ¬s + 1 ≤ s by omega]
  · simp [dK, pK, spike, h.ne', h.le, show i + 1 ≤ s by omega,
      show s - i = s - (i + 1) + 1 by omega, initialStep]

/-- The signed window which stops at the common last retained rank. -/
def shortWin (u : ℕ → ℝ) (i n : ℕ) : ℝ :=
  (∑ r ∈ Finset.range (n - i), u (i + r + 1)) - u i

private theorem shortWin_step (u : ℕ → ℝ) {i n : ℕ} (hi : i < n) :
    shortWin u i n = shortWin u (i + 1) n + 2 * u (i + 1) - u i := by
  have he (r : ℕ) : u (i + (r + 1) + 1) = u (i + 1 + r + 1) := by congr 1; omega
  unfold shortWin
  rw [show n - i = n - (i + 1) + 1 by omega, Finset.sum_range_succ']
  simp only [he, Nat.add_zero]
  ring

/-- Expand an individual backward coefficient and its window using the same final coefficient. -/
theorem backward_expansions (M : ℕ) (l : ℝ) (u A : ℕ → ℝ)
    (hA : ∀ i, A i = u i - l * u (i + 1)) {i : ℕ} (hi : 1 ≤ i) (hn : i ≤ M + 1) :
    u i = l ^ (M + 1 - i) * u (M + 1) + dot M (pK l i) A ∧
    shortWin u i (M + 1) =
      initialSequence l (M + 1 - i) * u (M + 1) + dot M (dK l i) A := by
  generalize he : M + 1 - i = k
  induction k generalizing i with
  | zero =>
      have ei : i = M + 1 := by omega
      subst i
      simp only [shortWin, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_sub,
        pow_zero, one_mul, initialSequence]
      have hp : dot M (pK l (M + 1)) A = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        simp [pK, show ¬M + 1 ≤ r + 1 by have := Finset.mem_range.mp hr; omega]
      have hd : dot M (dK l (M + 1)) A = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        simp [dK, show ¬M + 1 ≤ r + 1 by have := Finset.mem_range.mp hr; omega]
      simp [hp, hd]
  | succ k ih =>
      have he' : M + 1 - (i + 1) = k := by omega
      obtain ⟨hp, hd⟩ := ih (i := i + 1) (by omega) (by omega) he'
      have hdotp : dot M (pK l i) A = A i + l * dot M (pK l (i + 1)) A := by
        rw [show pK l i = fun s => spike i s + l * pK l (i + 1) s from funext (pK_step l i),
          dot_add, dot_spike hi (by omega), dot_mul]
      have hdotd : dot M (dK l i) A =
          -1 * A i + (dot M (dK l (i + 1)) A + (2 - l) * dot M (pK l (i + 1)) A) := by
        rw [show dK l i = fun s => -1 * spike i s + (dK l (i + 1) s + (2 - l) * pK l (i + 1) s)
          from funext (dK_step l i), dot_add, dot_mul, dot_spike hi (by omega), dot_add, dot_mul]
      have hui : u i = A i + l * u (i + 1) := by rw [hA]; ring
      constructor
      · rw [pow_succ, hdotp, hui, hp]
        ring
      · rw [initialStep, hdotd, shortWin_step u (show i < M + 1 by omega), hui, hd, hp]
        ring

/-- The window lengths one to three use the common retained endpoint. -/
theorem first_windows {M g : ℕ} {p : GainParameters} {Y : Word}
    (hM : 3 ≤ M) (hg : 1 ≤ g) (hz : p.z ∈ Set.Icc 0 1) (hY : 0 < Y.sum) :
    let j := M + g
    let u := back j (source M p.z Y)
    let w := u (M + 1)
    let W := revW M j p.z Y
    W 1 = shortWin u 1 (M + 1) ∧
      shortWin u 2 (M + 1) + payTwo p M g * w ≤ W 2 ∧
      shortWin u 3 (M + 1) + payThree p M g * w ≤ W 3 := by
  dsimp only
  let j := M + g
  let u := back j (source M p.z Y)
  let G := back j (correctionSeries M p.z)
  let W := revW M j p.z Y
  have hex (i : ℕ) : W i = (∑ r ∈ Finset.range M, u (i + r + 1)) - u i + G i :=
    revW_expand M j p.z Y i
  have hs (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ M + 1) :
      ∑ r ∈ Finset.range M, u (i + r + 1) =
        (∑ r ∈ Finset.range (M + 1 - i), u (i + r + 1)) +
          ∑ r ∈ Finset.range (i - 1), u (M + 2 + r) := by
    conv_lhs => rw [show M = M + 1 - i + (i - 1) by omega, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    omega
  have hG1 : G 1 = 0 := by
    unfold G
    rw [back_eq (show 1 ≤ j by dsimp [j]; omega)]
    exact coeff_correctionSeries_tail (by omega) hz (by dsimp [j]; omega)
  obtain ⟨hpay2, hpay3⟩ := window_payments hM hg hz hY
  change _ ≤ u (M + 2) + G 2 at hpay2
  change _ ≤ u (M + 2) + u (M + 3) + G 3 at hpay3
  change W 1 = shortWin u 1 (M + 1) ∧
      shortWin u 2 (M + 1) + payTwo p M g * u (M + 1) ≤ W 2 ∧
      shortWin u 3 (M + 1) + payThree p M g * u (M + 1) ≤ W 3
  refine ⟨?_, ?_, ?_⟩
  · rw [hex, hs _ (by omega) (by omega), hG1]
    simp [shortWin]
  · rw [hex, hs _ (by omega) (by omega)]
    simp only [shortWin, Nat.reduceSub, Finset.sum_range_one, Nat.add_zero]
    linarith only [hpay2]
  · rw [hex, hs _ (by omega) (by omega)]
    simp only [shortWin, Nat.reduceSub]
    rw [show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.add_zero, show M + (1 + 1) + 1 = M + 3 by omega]
    linarith only [hpay3]

/-- The extra single-test inequality is weighted by two. -/
def theta (solo : Bool) : ℝ := if solo then 2 else 0

def alpha (three solo : Bool) (p : GainParameters) : ℝ :=
  1 + p.c - testRate three solo p - (p.z - p.b)

def beta (p : GainParameters) : ℝ := 1 + p.c - pathRate p.b - (p.z - p.b)

def sigma (p : GainParameters) : ℝ := (p.z - p.b) * (pathRate p.b - p.b)

def scalarContribution (three solo : Bool) (p : GainParameters) (s : ℕ) : ℝ :=
  let l := 1 + p.c
  alpha three solo p * dK l 1 s +
    VatterGain.gainLoad three solo p * (dK l 2 s + p.b * dK l 3 s) +
    theta solo * (beta p * pK l 1 s +
      sigma p * (pK l 2 s + p.b * pK l 3 s + p.b ^ 2 * pK l 4 s))

theorem gainCoefficient_collect (three solo : Bool) (p : GainParameters) {s : ℕ}
    (hs : 1 ≤ s) :
    gainCoefficient three solo p s = 1 + scalarContribution three solo p s := by
  unfold gainCoefficient scalarContribution alpha beta sigma theta VatterGain.gainLoad pathRate
  rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s by omega) with rfl | rfl | rfl | h
  · norm_num [pK, dK, prefixSum]; ring
  · norm_num [pK, dK, prefixSum]; ring
  · norm_num [pK, dK, prefixSum]; ring
  · simp only [pK, dK, ite_eq_left hs, ite_eq_left (show 2 ≤ s by omega),
      ite_eq_left (show 3 ≤ s by omega), ite_eq_left h, min_eq_right (show 3 ≤ s by omega),
      min_eq_right h]
    norm_num [prefixSum]
    ring

private theorem dot_collect (M : ℕ) (three solo : Bool) (p : GainParameters) (A : ℕ → ℝ) :
    let l := 1 + p.c
    dot M (gainCoefficient three solo p) A =
      (∑ r ∈ Finset.range M, A (r + 1)) +
      alpha three solo p * dot M (dK l 1) A +
      VatterGain.gainLoad three solo p * (dot M (dK l 2) A + p.b * dot M (dK l 3) A) +
      theta solo * (beta p * dot M (pK l 1) A +
        sigma p * (dot M (pK l 2) A + p.b * dot M (pK l 3) A + p.b ^ 2 * dot M (pK l 4) A)) := by
  have he : dot M (gainCoefficient three solo p) A =
      dot M (fun s => 1 + scalarContribution three solo p s) A := by
    apply Finset.sum_congr rfl
    intro r _
    rw [gainCoefficient_collect three solo p (by omega : 1 ≤ r + 1)]
  rw [he]
  simp only [dot, scalarContribution, add_mul, mul_add, mul_assoc, Finset.sum_add_distrib,
    Finset.mul_sum, one_mul]
  ring

/-- The truncated expression equals the lower bound (7.10) after scalar collection. -/
theorem collect_lowerBound (three solo : Bool) (p : GainParameters)
    {M : ℕ} (hM : 3 ≤ M) (g : ℕ) (u A : ℕ → ℝ)
    (hA : ∀ i, A i = u i - (1 + p.c) * u (i + 1)) :
    let w := u (M + 1)
    VatterGain.lowerBound three solo p M g A w =
      (∑ r ∈ Finset.range M, A (r + 1)) - A 0 +
      alpha three solo p * shortWin u 1 (M + 1) +
      VatterGain.gainLoad three solo p *
        ((shortWin u 2 (M + 1) + payTwo p M g * w) +
          p.b * (shortWin u 3 (M + 1) + payThree p M g * w)) +
      theta solo * (A 0 + beta p * u 1 + sigma p * (u 2 + p.b * u 3 + p.b ^ 2 * u 4)) := by
  dsimp only
  let l := 1 + p.c
  obtain ⟨h1, hw1⟩ := backward_expansions M l u A hA (by omega : 1 ≤ 1) (by omega)
  obtain ⟨h2, hw2⟩ := backward_expansions M l u A hA (by omega : 1 ≤ 2) (by omega)
  obtain ⟨h3, hw3⟩ := backward_expansions M l u A hA (by omega : 1 ≤ 3) (by omega)
  obtain ⟨h4, _⟩ := backward_expansions M l u A hA (by omega : 1 ≤ 4) (by omega)
  let w := u (M + 1)
  have he : VatterGain.lowerBound three solo p M g A w =
      (theta solo - 1) * A 0 + dot M (gainCoefficient three solo p) A +
        VatterGain.gainTail three solo p M g * w := rfl
  change VatterGain.lowerBound three solo p M g A w = _
  rw [he, dot_collect, gainTail_pay, gainCoefficient_collect three solo p (by omega : 1 ≤ M + 1),
    hw1, hw2, hw3, h1, h2, h3, h4]
  simp only [scalarContribution, pK, dK, ite_eq_left (show 1 ≤ M + 1 by omega),
    ite_eq_left (show 2 ≤ M + 1 by omega), ite_eq_left (show 3 ≤ M + 1 by omega),
    ite_eq_left (show 4 ≤ M + 1 by omega)]
  ring

end

end VatterExpansion

#print axioms VatterExpansion.backward_expansions
#print axioms VatterExpansion.first_windows
#print axioms VatterExpansion.gainCoefficient_collect
#print axioms VatterExpansion.collect_lowerBound

