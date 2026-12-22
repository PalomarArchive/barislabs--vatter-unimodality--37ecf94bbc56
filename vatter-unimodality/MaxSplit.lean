module

public import CoreProfile
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Ring

/-!
# A maximum split and its gain

The split is proved by the last-eligible-position recurrence and induction on
the length of the right arm. This proof works with zero host capacities too.
-/

@[expose] public section


namespace Vatter

open PowerSeries

/-- Every capacity in the host is at most the given ceiling. -/
def Bounded (M : ℕ) (X : Word) : Prop := ∀ a ∈ X, a ≤ M

theorem Bounded.of_prefix {M : ℕ} {U X : Word} (h : Bounded M X) (p : U <+: X) :
    Bounded M U := fun a ha => h a (p.mem ha)

private theorem column_none_iff (d : ℕ) (X : Word) :
    column d X = none ↔ Bounded d X := by
  induction X with
  | nil => simp [column, Bounded]
  | cons a X ih =>
      by_cases h : d < a
      · simp [column, h, Bounded, not_le_of_gt h]
      · simpa [column, h, Bounded, List.forall_mem_cons, le_of_not_gt h] using ih

theorem lastPrefix_none_iff (d : ℕ) (X : Word) :
    lastPrefix d X = none ↔ Bounded d X := by
  rw [lastPrefix, Option.map_eq_none_iff, column_none_iff]
  simp [Bounded]

theorem lastPrefix_append (d : ℕ) (H Y : Word) :
    lastPrefix d (H ++ Y) =
      (lastPrefix d Y).elim (lastPrefix d H) (fun V => some (H ++ V)) := by
  cases hy : lastPrefix d Y with
  | some V =>
      obtain ⟨a, S, rfl, ha, hs⟩ := (lastPrefix_eq_some_iff d Y V).mp hy
      exact (lastPrefix_eq_some_iff d _ _).mpr ⟨a, S, by simp [List.append_assoc], ha, hs⟩
  | none =>
      have hY := (lastPrefix_none_iff d Y).mp hy
      cases hh : lastPrefix d H with
      | none =>
          have hH := (lastPrefix_none_iff d H).mp hh
          exact (lastPrefix_none_iff d _).mpr <| fun a ha =>
            (List.mem_append.mp ha).elim (hH a) (hY a)
      | some U =>
          obtain ⟨a, S, rfl, ha, hs⟩ := (lastPrefix_eq_some_iff d H U).mp hh
          exact (lastPrefix_eq_some_iff d _ _).mpr ⟨a, S ++ Y, by simp [List.append_assoc],
            ha, fun b hb => (List.mem_append.mp hb).elim (hs b) (hY b)⟩

theorem lastPrefix_snoc_of_lt (X : Word) {d a : ℕ} (h : d < a) :
    lastPrefix d (X ++ [a]) = some X :=
  (lastPrefix_eq_some_iff d _ _).mpr ⟨a, [], rfl, h, by simp⟩

private theorem lastPrefix_shorter {d : ℕ} {X Y : Word} (h : lastPrefix d X = some Y) :
    Y.length < X.length := by
  obtain ⟨a, S, rfl, _, _⟩ := (lastPrefix_eq_some_iff d X Y).mp h
  simp only [List.length_append, List.length_cons]
  omega

private theorem lastPrefix_isPrefix {d : ℕ} {X Y : Word} (h : lastPrefix d X = some Y) :
    Y <+: X := by
  obtain ⟨a, S, rfl, _, _⟩ := (lastPrefix_eq_some_iff d X Y).mp h
  exact ⟨a :: S, rfl⟩

/-- Real generating series for an optional host. -/
noncomputable def optionSeries (X : Option Word) : PowerSeries ℝ := mk (profile X)

/-- Real generating series for a host. -/
noncomputable def hostSeries (X : Word) : PowerSeries ℝ := optionSeries (some X)

@[simp] theorem coeff_optionSeries (X : Option Word) (n : ℕ) :
    coeff n (optionSeries X) = profile X n := coeff_mk _ _

@[simp] theorem coeff_hostSeries (X : Word) (n : ℕ) :
    coeff n (hostSeries X) = profile (some X) n := coeff_mk _ _

@[simp] theorem optionSeries_none : optionSeries none = 0 := by
  ext n
  simp

@[simp] theorem optionSeries_some (X : Word) : optionSeries (some X) = hostSeries X := rfl

@[simp] theorem hostSeries_empty : hostSeries [] = 1 := by
  ext n
  simp [coeff_one]

/-- The finite allowed-part series minus one. -/
noncomputable def kernel (M : ℕ) : PowerSeries ℝ :=
  (∑ d ∈ Finset.range M, X^(d+1)) - 1

/-- The gain from appending a position of maximum capacity. -/
noncomputable def gain (M : ℕ) (H : Word) : PowerSeries ℝ :=
  1 + kernel M * hostSeries H

private theorem profile_last_recurrence (T : Word) (n : ℕ) :
    profile (some T) (n+1) =
      ∑ j ∈ Finset.range (n+1), profile (lastPrefix (n-j) T) j := by
  simpa only [profile, Rat.cast_sum] using
    congrArg (fun q : ℚ => (q : ℝ)) (rank_last_recurrence T n)

/-- The last-letter recurrence in the formal power series ring. -/
theorem hostSeries_recurrence {M : ℕ} (T : Word) (hT : Bounded M T) :
    hostSeries T = 1 + ∑ d ∈ Finset.range M, X^(d+1) * optionSeries (lastPrefix d T) := by
  ext n
  simp only [map_add, map_sum, coeff_hostSeries]
  cases n with
  | zero => simp [coeff_X_pow_mul']
  | succ n =>
      rw [coeff_one, ite_eq_right (Nat.succ_ne_zero _), zero_add, profile_last_recurrence]
      let term (d : ℕ) := coeff (n+1) (X^(d+1) * optionSeries (lastPrefix d T))
      change _ = ∑ d ∈ Finset.range M, term d
      have heq : (∑ j ∈ Finset.range (n+1), profile (lastPrefix (n-j) T) j) =
          ∑ d ∈ Finset.range (n+1), term d := by
        rw [← Finset.sum_range_reflect term]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        change _ = term (n+1-1-j)
        unfold term
        rw [coeff_X_pow_mul', ite_eq_left (by omega), coeff_optionSeries]
        simp only [Nat.add_sub_cancel]
        congr 1
        omega
      rw [heq]
      have hzeroN (d : ℕ) (hd : d ∉ Finset.range (n+1)) : term d = 0 := by
        have hd' : ¬d ≤ n := fun h => hd (Finset.mem_range.mpr (by omega))
        simp [term, coeff_X_pow_mul', hd']
      have hzeroM (d : ℕ) (hd : d ∉ Finset.range M) : term d = 0 := by
        have hd' : M ≤ d := by simpa using hd
        have hnone : lastPrefix d T = none :=
          (lastPrefix_none_iff d T).mpr (fun a ha => (hT a ha).trans hd')
        simp [term, hnone]
      calc
        _ = ∑ d ∈ Finset.range (max (n+1) M), term d :=
          Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun d _ hd => hzeroN d hd
        _ = _ := (Finset.sum_subset (Finset.range_mono (le_max_right _ _))
          fun d _ hd => hzeroM d hd).symm

/-- Maximum split, oriented with the gain on the left arm. -/
theorem maximum_split (M : ℕ) (H Y : Word) (hH : Bounded M H) (hY : Bounded M Y) :
    hostSeries (H ++ M :: Y) = hostSeries H + gain M H * hostSeries Y := by
  induction q : Y.length using Nat.strong_induction_on generalizing Y with
  | ind q ih =>
      have hwhole : Bounded M (H ++ M :: Y) := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hH a ha
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact le_rfl
          · exact hY a ha
      have hterm (d : ℕ) (hd : d ∈ Finset.range M) :
          optionSeries (lastPrefix d (H ++ M :: Y)) =
            hostSeries H + gain M H * optionSeries (lastPrefix d Y) := by
        have hd' := Finset.mem_range.mp hd
        rw [show H ++ M :: Y = (H ++ [M]) ++ Y by simp, lastPrefix_append]
        cases hy : lastPrefix d Y with
        | none => simp [lastPrefix_snoc_of_lt H hd']
        | some V =>
            have hv := lastPrefix_shorter hy
            simpa using (ih V.length (by omega) V (hY.of_prefix (lastPrefix_isPrefix hy)) rfl)
      rw [hostSeries_recurrence (H ++ M :: Y) hwhole, hostSeries_recurrence Y hY]
      trans 1 + ∑ d ∈ Finset.range M,
        X^(d+1) * (hostSeries H + gain M H * optionSeries (lastPrefix d Y))
      · congr 1
        apply Finset.sum_congr rfl
        intro d hd
        rw [hterm d hd]
      · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [show (∑ d ∈ Finset.range M, X^(d+1) * (gain M H * optionSeries (lastPrefix d Y))) =
            gain M H * ∑ d ∈ Finset.range M, X^(d+1) * optionSeries (lastPrefix d Y) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          ring]
        simp only [gain, kernel]
        ring

theorem maximum_split_other (M : ℕ) (H Y : Word) (hH : Bounded M H) (hY : Bounded M Y) :
    hostSeries (H ++ M :: Y) = hostSeries Y + gain M Y * hostSeries H := by
  rw [maximum_split M H Y hH hY]
  unfold gain
  ring

/-- The gain factors across a position of maximum capacity. -/
theorem gain_product (M : ℕ) (H Y : Word) (hH : Bounded M H) (hY : Bounded M Y) :
    gain M (H ++ M :: Y) = gain M H * gain M Y := by
  unfold gain
  rw [maximum_split M H Y hH hY]
  unfold gain
  ring

theorem gain_eq_append (M : ℕ) (H : Word) (hH : Bounded M H) :
    gain M H = hostSeries (H ++ [M]) - hostSeries H := by
  rw [show H ++ [M] = H ++ M :: [] by rfl, maximum_split M H [] hH (by simp [Bounded])]
  simp

end Vatter
