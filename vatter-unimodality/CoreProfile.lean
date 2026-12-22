module

public import FittingRanks
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Real rank profiles and unimodality

The real profile is the coercion of the exact rational cardinalities.
-/

@[expose] public section


namespace Vatter

/-- Real rank profile, with an absent host assigned zero at all ranks. -/
noncomputable def profile (X : Option Word) (n : ℕ) : ℝ := (rank X n : ℝ)

@[simp] theorem profile_none (n : ℕ) : profile none n = 0 := by
  cases n <;> simp [profile, rank]

@[simp] theorem profile_zero (X : Word) : profile (some X) 0 = 1 := by
  simp [profile, rank]

theorem profile_eq_card (X : Word) (n : ℕ) :
    profile (some X) n = (wordsOfWeight X n).card := by
  simp [profile, rank_eq_card]

theorem profile_nonneg (X : Word) (n : ℕ) : 0 ≤ profile (some X) n := by
  rw [profile_eq_card]
  exact_mod_cast Nat.zero_le _

theorem Fits.sum_le {U X : Word} (h : Fits U X) : U.sum ≤ X.sum := by
  induction h with
  | nil => simp
  | skip a _ ih => simp only [List.sum_cons]; omega
  | take hd hda _ ih => simp only [List.sum_cons]; omega

theorem exists_fit_sum (X : Word) (n : ℕ) (hn : n ≤ X.sum) :
    ∃ U, Fits U X ∧ U.sum = n := by
  induction X generalizing n with
  | nil => exact ⟨[], .nil [], by simpa [eq_comm] using hn⟩
  | cons a X ih =>
      simp only [List.sum_cons] at hn
      by_cases h : n ≤ X.sum
      · obtain ⟨U, hU, hw⟩ := ih n h
        exact ⟨U, .skip a hU, hw⟩
      · obtain ⟨U, hU, hw⟩ := ih X.sum le_rfl
        exact ⟨(n-X.sum) :: U, .take (by omega) (by omega) hU,
          by simp only [List.sum_cons, hw]; omega⟩

/-- The profile is positive at every rank from zero through the host's total weight. -/
theorem profile_pos_iff (X : Word) (n : ℕ) :
    0 < profile (some X) n ↔ n ≤ X.sum := by
  rw [profile_eq_card, Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨hf, rfl⟩ := mem_wordsOfWeight.mp hU
    exact hf.sum_le
  · intro hn
    obtain ⟨U, hf, hw⟩ := exists_fit_sum X n hn
    exact ⟨U, mem_wordsOfWeight.mpr ⟨hf, hw⟩⟩

theorem profile_eq_zero_iff (X : Word) (n : ℕ) :
    profile (some X) n = 0 ↔ X.sum < n := by
  rw [← not_le, ← profile_pos_iff]
  constructor
  · intro h
    simp [h]
  · intro h
    exact le_antisymm (le_of_not_gt h) (profile_nonneg X n)

@[simp] theorem profile_empty (n : ℕ) :
    profile (some []) n = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · exact (profile_eq_zero_iff [] n).mpr (by simp; omega)

theorem profile_one {X : Word} (h : 0 < X.sum) : profile (some X) 1 = 1 := by
  obtain ⟨U, hf, hw⟩ := exists_fit_sum X 1 h
  have singleton (V : Word) (hV : Fits V X) (hw : V.sum = 1) : V = [1] := by
    cases V with
    | nil => simp at hw
    | cons a V =>
        have ha := hV.pos_of_mem List.mem_cons_self
        cases V with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hw
            subst a
            rfl
        | cons b V =>
            have hb : 0 < b := hV.pos_of_mem (by simp)
            simp only [List.sum_cons] at hw
            omega
  have hpart : wordsOfWeight X 1 = {[1]} := by
    rw [singleton U hf hw] at hf
    ext V
    simp only [mem_wordsOfWeight, Finset.mem_singleton]
    exact ⟨fun hV => singleton V hV.1 hV.2, by rintro rfl; exact ⟨hf, by simp⟩⟩
  simp [profile_eq_card, hpart]

/-- A real sequence has a weakly increasing segment followed by a weakly decreasing segment. -/
def RankUnimodal (f : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, (∀ i < k, f i ≤ f (i+1)) ∧ ∀ i ≥ k, f (i+1) ≤ f i

/-- The manuscript's (O), indexed by the middle rank minus two. -/
def OrdinaryCondition (X : Word) : Prop :=
  ∀ n : ℕ, profile (some X) (n+2) ≤ profile (some X) (n+1) →
    profile (some X) (n+1) * profile (some X) (n+3) ≤ profile (some X) (n+2)^2

/-- The ordinary determinant assertion implies rank-unimodality, including the empty host. -/
theorem unimodal_of_ordinary (X : Word) (h : OrdinaryCondition X) :
    RankUnimodal (profile (some X)) := by
  let f := profile (some X)
  by_cases hempty : X.sum = 0
  · refine ⟨0, by omega, ?_⟩
    intro i hi
    change f (i+1) ≤ f i
    have hz : f (i+1) = 0 := (profile_eq_zero_iff X _).mpr (by omega)
    rw [hz]
    exact profile_nonneg X _
  have hfirst : f 0 = f 1 := by
    rw [show f 0 = 1 from profile_zero X, show f 1 = 1 from profile_one (by omega)]
  have hkeep (n : ℕ) (hn : f (n+2) ≤ f (n+1)) : f (n+3) ≤ f (n+2) := by
    by_cases hz : f (n+1) = 0
    · have hp := (profile_eq_zero_iff X _).mp hz
      have hnext : f (n+3) = 0 := (profile_eq_zero_iff X _).mpr (by omega)
      rw [hnext]
      exact profile_nonneg X _
    · have hp : 0 < f (n+1) := lt_of_le_of_ne (profile_nonneg X _) (Ne.symm hz)
      apply le_of_mul_le_mul_left _ hp
      calc
        _ ≤ f (n+2)^2 := h n hn
        _ ≤ _ := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hn (profile_nonneg X _)
  have hex : ∃ n : ℕ, f (n+2) ≤ f (n+1) :=
    ⟨X.sum, le_of_eq (by
      rw [show f (X.sum+2) = 0 from (profile_eq_zero_iff X _).mpr (by omega),
        show f (X.sum+1) = 0 from (profile_eq_zero_iff X _).mpr (by omega)])⟩
  let k := Nat.find hex
  refine ⟨k+1, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact hfirst.le
    | succ i =>
        exact le_of_lt (lt_of_not_ge (Nat.find_min hex (show i < k by omega)))
  · have htail (n : ℕ) : f (k+n+2) ≤ f (k+n+1) := by
      induction n with
      | zero => simpa [k] using Nat.find_spec hex
      | succ n => exact hkeep (k+n) (by simpa using ‹f (k+n+2) ≤ f (k+n+1)›)
    intro i hi
    simpa [show k+(i-(k+1))+2 = i+1 by omega, show k+(i-(k+1))+1 = i by omega]
      using htail (i-(k+1))

end Vatter
