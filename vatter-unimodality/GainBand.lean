module

public import GainExtension

/-! The finite-sum sign argument at the end of Section 7.4. -/

@[expose] public section


namespace VatterGain

open VatterSigns
open scoped BigOperators

noncomputable section

/-- The witness alternatives (7.2) and (7.3), with common identities kept separate. -/
def Witness (solo : Bool) (M : ℕ) (A B : ℕ → ℝ) : Prop :=
  (solo = false ∧ B 0 ≤ 0 ∧ (∀ i, 1 ≤ i → i ≤ M → 0 ≤ A i)) ∨
    ∃ d, 1 ≤ d ∧ d ≤ M ∧ (∀ l, l ≤ d → (∑ i ∈ Finset.range l, B i) ≤ 0) ∧
      (∑ i ∈ Finset.range d, B i) = 0 ∧ (∀ i, d ≤ i → i ≤ M → 0 ≤ A i)

/-- A finite Abel transform, in the orientation of the witness inequalities. -/
theorem sum_parts (d : ℕ) (E B : ℕ → ℝ) :
    E d * (∑ i ∈ Finset.range d, B i) - (∑ i ∈ Finset.range d, E i * B i) =
      ∑ i ∈ Finset.range d, (E (i + 1) - E i) * (∑ j ∈ Finset.range (i + 1), B j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ (f := fun i =>
      (E (i + 1) - E i) * (∑ j ∈ Finset.range (i + 1), B j)), ← ih]
    simp only [Finset.sum_range_succ (n := d)]
    ring

/-- Increasing weights give a nonnegative weighted sum in the window case. -/
theorem window_sum_nonneg {d : ℕ} {E B : ℕ → ℝ}
    (hstep : ∀ i, i < d → E i ≤ E (i + 1))
    (hprefix : ∀ l, l ≤ d → (∑ i ∈ Finset.range l, B i) ≤ 0)
    (htotal : (∑ i ∈ Finset.range d, B i) = 0) :
    0 ≤ ∑ i ∈ Finset.range d, E i * B i := by
  have hn : (∑ i ∈ Finset.range d,
      (E (i + 1) - E i) * (∑ j ∈ Finset.range (i + 1), B j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hstep i hi'))
      (hprefix (i + 1) hi')
  have he := sum_parts d E B
  rw [htotal, mul_zero, zero_sub] at he
  rw [← he] at hn
  linarith

/-- Substitute A_i=B_i+zA_{i+1} into the first d terms of the lower bound. -/
theorem expand_core {z : ℝ} {C E A B : ℕ → ℝ} (d : ℕ)
    (hstep : ∀ i, E (i + 1) = z * E i + C (i + 1))
    (hrel : ∀ i, i < d → B i = A i - z * A (i + 1)) :
    E 0 * A 0 + (∑ i ∈ Finset.range d, C (i + 1) * A (i + 1)) =
      (∑ i ∈ Finset.range d, E i * B i) + E d * A d := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Finset.sum_range_succ (n := d)]
    rw [← add_assoc, ih (fun i hi => hrel i (by omega))]
    rw [hstep d, hrel d (by omega)]
    ring

private theorem witness_core {solo : Bool} {M : ℕ} {E A B : ℕ → ℝ}
    (hM : 1 ≤ M) (hWitness : Witness solo M A B)
    (hzero : solo = false → E 0 = -1)
    (hinc : ∀ i, i < M → E i ≤ E (i + 1)) :
    ∃ d, 1 ≤ d ∧ d ≤ M ∧ (∀ i, d ≤ i → i ≤ M → 0 ≤ A i) ∧
      0 ≤ ∑ i ∈ Finset.range d, E i * B i := by
  rcases hWitness with ⟨hsolo, hB, hA⟩ | ⟨d, hd, hdM, hpre, htotal, hA⟩
  · refine ⟨1, le_rfl, hM, hA, ?_⟩
    rw [Finset.sum_range_one, hzero hsolo, neg_one_mul]
    linarith
  · exact ⟨d, hd, hdM, hA,
      window_sum_nonneg (fun i hi => hinc i (hi.trans_le hdM)) hpre htotal⟩

private theorem tail_nonneg {C A : ℕ → ℝ} {d m M : ℕ}
    (hm : m ≤ M)
    (hc : ∀ i, 1 ≤ i → i ≤ M → 0 ≤ C i)
    (ha : ∀ i, d ≤ i → i ≤ M → 0 ≤ A i) :
    0 ≤ ∑ i ∈ Finset.Ico d m, C (i + 1) * A (i + 1) := by
  apply Finset.sum_nonneg
  intro i hi
  obtain ⟨hid, him⟩ := Finset.mem_Ico.mp hi
  exact mul_nonneg (hc (i + 1) (by omega) (by omega)) (ha (i + 1) (by omega) (by omega))

private theorem retain_last {M d : ℕ} {z : ℝ} {C E A B : ℕ → ℝ}
    (hd : 1 ≤ d) (hdM : d ≤ M)
    (hstep : ∀ i, E (i + 1) = z * E i + C (i + 1))
    (hc : ∀ i, 1 ≤ i → i ≤ M → 0 ≤ C i)
    (he : 0 ≤ E d) (heM : C M ≤ E M)
    (ha : ∀ i, d ≤ i → i ≤ M → 0 ≤ A i)
    (hb : 0 ≤ ∑ i ∈ Finset.range d, E i * B i)
    (hrel : ∀ i, i < d → B i = A i - z * A (i + 1)) :
    C M * A M ≤ E 0 * A 0 + (∑ i ∈ Finset.range M, C (i + 1) * A (i + 1)) := by
  by_cases heq : d = M
  · subst M
    rw [expand_core d hstep hrel]
    have hm := mul_le_mul_of_nonneg_right heM (ha d le_rfl le_rfl)
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    rw [Finset.sum_range_succ (n := m), ← add_assoc]
    have hsplit := Finset.sum_range_add_sum_Ico
      (f := fun i => C (i + 1) * A (i + 1)) (show d ≤ m by omega)
    rw [← hsplit, ← add_assoc, expand_core d hstep hrel]
    have hp := mul_nonneg he (ha d le_rfl hdM)
    have ht := tail_nonneg (Nat.le_succ m) hc ha
    linarith

/-- The full right-hand side of (7.10), using zero-based range indices. -/
def lowerBound (three solo : Bool) (p : GainParameters) (M g : ℕ)
    (A : ℕ → ℝ) (w : ℝ) : ℝ :=
  accumulated three solo p 0 * A 0 +
    (∑ i ∈ Finset.range M, gainCoefficient three solo p (i + 1) * A (i + 1)) +
    gainTail three solo p M g * w

/-- The lower bound is nonnegative in both witness cases, including g=1. -/
theorem lowerBound_nonneg {M g : ℕ} {solo : Bool} {p : GainParameters}
    {A B : ℕ → ℝ} {w : ℝ}
    (h : Domain (M == 3) p)
    (hcut : 1 + p.c - testRate (M == 3) solo p ≤ p.z - p.b)
    (hM : 3 ≤ M) (hw : 0 ≤ w)
    (hg : 2 ≤ g ∨ (g = 1 ∧ 6 ≤ M))
    (hWitness : Witness solo M A B)
    (hrel : ∀ i, i < M → B i = A i - p.z * A (i + 1))
    (hone : g = 1 → A M = w * rankOne p M) :
    0 ≤ lowerBound (M == 3) solo p M g A w := by
  let C := gainCoefficient (M == 3) solo p
  let E := accumulated (M == 3) solo p
  have hzero : solo = false → E 0 = -1 := by intro hf; simp [E, accumulated, hf]
  have hstep : ∀ i, E (i + 1) = p.z * E i + C (i + 1) := fun _ => rfl
  have hsigns := (coefficient_and_steps h hcut hM).2
  have hinc (i) (hi : i < M) : E i ≤ E (i + 1) := by
    simpa using (hsigns (i + 1) (by omega) (by omega)).2
  obtain ⟨d, hd, hdM, hA, hB⟩ :=
    witness_core (by omega) hWitness hzero hinc
  have hkeep := retain_last hd hdM hstep (fun i hi hiM => (hsigns i hi hiM).1)
    (accumulated_nonnegative h hcut hM hd hdM)
    (accumulated_ge_coefficient h hcut hM (by omega) le_rfl) hA hB
    (fun i hi => hrel i (hi.trans_le hdM))
  change 0 ≤ E 0 * A 0 + (∑ i ∈ Finset.range M, C (i + 1) * A (i + 1)) +
    gainTail (M == 3) solo p M g * w
  rcases hg with htwo | ⟨rfl, hsix⟩
  · have hc : 0 ≤ C M := (hsigns M (by omega) le_rfl).1
    have hp := mul_nonneg hc (hA M hdM le_rfl)
    have ht := mul_nonneg (gainTail_nonneg h hcut hM htwo) hw
    linarith
  · have hf : (M == 3) = false := by simp [show M ≠ 3 by omega]
    have hn : 0 ≤ gainTail (M == 3) solo p M 1 + C M * rankOne p M := by
      dsimp only [C]
      rw [hf] at h hcut ⊢
      exact gainTail_gapOne h hcut hsix
    have hp := mul_nonneg hn hw
    rw [hone rfl] at hkeep
    nlinarith only [hp, hkeep]

/-- The same witness calculation proves L ≥ 0 in the preliminary easy case. -/
theorem preliminary_nonneg {M : ℕ} {solo : Bool} {z : ℝ} {A B : ℕ → ℝ}
    (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hM : 1 ≤ M)
    (hWitness : Witness solo M A B)
    (hrel : ∀ i, i < M → B i = A i - z * A (i + 1)) :
    0 ≤ (∑ i ∈ Finset.range M, A (i + 1)) - A 0 := by
  let E := initialSequence z
  let C : ℕ → ℝ := fun _ => 1
  have hzero : solo = false → E 0 = -1 := fun _ => rfl
  have hstep : ∀ i, E (i + 1) = z * E i + C (i + 1) := by
    intro i
    change 1 + z * E i = z * E i + 1
    ring
  have hinc (i : ℕ) : E i ≤ E (i + 1) := by
    induction i with
    | zero =>
      change (-1 : ℝ) ≤ 1 + z * (-1)
      linarith
    | succ i ih =>
      calc
        E (i + 1) = z * E i + 1 := hstep i
        _ ≤ z * E (i + 1) + 1 := add_le_add (mul_le_mul_of_nonneg_left ih hz) le_rfl
        _ = E (i + 2) := (hstep (i + 1)).symm
  obtain ⟨d, hd, hdM, hA, hB⟩ :=
    witness_core hM hWitness hzero (fun i _ => hinc i)
  have hE (i : ℕ) (hi : 1 ≤ i) : 0 ≤ E i := by
    have h1 : 0 ≤ E 1 := by change 0 ≤ 1 + z * (-1); linarith
    exact h1.trans ((monotone_nat_of_le_succ hinc) hi)
  have hc : ∀ i, 1 ≤ i → i ≤ M → 0 ≤ C i := by intro i _ _; change (0 : ℝ) ≤ 1; norm_num
  have ht := tail_nonneg le_rfl hc hA
  have hsplit := Finset.sum_range_add_sum_Ico (f := fun i => C (i + 1) * A (i + 1)) hdM
  have he : 0 ≤ E 0 * A 0 + (∑ i ∈ Finset.range M, C (i + 1) * A (i + 1)) := by
    rw [← hsplit, ← add_assoc, expand_core d hstep (fun i hi => hrel i (hi.trans_le hdM))]
    exact add_nonneg (add_nonneg hB (mul_nonneg (hE d hd) (hA d le_rfl hdM))) ht
  have he0 : E 0 = -1 := rfl
  simpa [C, he0, sub_eq_add_neg, add_comm] using he

end

end VatterGain

#print axioms VatterGain.sum_parts
#print axioms VatterGain.window_sum_nonneg
#print axioms VatterGain.expand_core
#print axioms VatterGain.lowerBound_nonneg
#print axioms VatterGain.preliminary_nonneg
