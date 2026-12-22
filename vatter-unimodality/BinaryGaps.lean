module

public import Centre
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Binary gaps and their gain series

A nonempty list of run lengths records the unit runs and the two end gaps,
including empty runs. The gain is a product over this list.
-/

@[expose] public section


namespace Vatter

open PowerSeries

/-- Every capacity is one or two. -/
def IsBinary (X : Word) : Prop := ∀ a ∈ X, a = 1 ∨ a = 2

theorem IsBinary.bounded {X : Word} (h : IsBinary X) : Bounded 2 X := by
  intro a ha
  rcases h a ha with rfl | rfl <;> decide

/-- The unit run of length g. -/
def unitHost (g : ℕ) : Word := List.replicate g 1

/-- The host obtained by separating adjacent unit runs by twos. -/
def gapHost : List ℕ → Word
  | [] => []
  | g :: gs => unitHost g ++ gs.flatMap (fun a => 2 :: unitHost a)

theorem gapHost_cons_cons (g a : ℕ) (as : List ℕ) :
    gapHost (g :: a :: as) = unitHost g ++ 2 :: gapHost (a :: as) := rfl

theorem gapHost_snoc (gs : List ℕ) (g : ℕ) (h : gs ≠ []) :
    gapHost (gs ++ [g]) = gapHost gs ++ 2 :: unitHost g := by
  cases gs with
  | nil => contradiction
  | cons a as => simp [gapHost, List.flatMap_append, List.append_assoc]

theorem unitHost_binary (g : ℕ) : IsBinary (unitHost g) := by
  intro a ha
  exact Or.inl (List.eq_of_mem_replicate ha)

theorem gapHost_binary (gs : List ℕ) : IsBinary (gapHost gs) := by
  induction gs with
  | nil => simp [gapHost, IsBinary]
  | cons g gs ih =>
      cases gs with
      | nil => simpa [gapHost] using unitHost_binary g
      | cons a as =>
          rw [gapHost_cons_cons]
          intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact unitHost_binary g d hd
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact Or.inr rfl
            · exact ih d hd

/-- Every binary host has a nonempty gap encoding, even the empty host. -/
theorem exists_gapHost (X : Word) (h : IsBinary X) :
    ∃ gs : List ℕ, gs ≠ [] ∧ gapHost gs = X := by
  induction X with
  | nil => exact ⟨[0], by simp, rfl⟩
  | cons a X ih =>
      obtain ⟨gs, hs, rfl⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      cases gs with
      | nil => contradiction
      | cons g gs =>
          rcases h a List.mem_cons_self with rfl | rfl
          · exact ⟨(g+1) :: gs, by simp, rfl⟩
          · exact ⟨0 :: g :: gs, by simp, rfl⟩

/-- The interval series 1 + x + ⋯ + x^(r−1). -/
noncomputable def intervalSeries (r : ℕ) : PowerSeries ℝ := ∑ i ∈ Finset.range r, X^i

@[simp] theorem coeff_intervalSeries (r n : ℕ) :
    coeff n (intervalSeries r) = if n < r then 1 else 0 := by
  simp [intervalSeries, coeff_X_pow]

theorem intervalSeries_succ (n : ℕ) : intervalSeries (n+1) = 1 + X * intervalSeries n := by
  simp only [intervalSeries, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]
  ac_rfl

theorem intervalSeries_add (a b : ℕ) :
    intervalSeries (a+b) = intervalSeries a + X^a * intervalSeries b := by
  simp [intervalSeries, Finset.sum_range_add, Finset.mul_sum, pow_add]

/-- Unit-run series is an interval. -/
theorem hostSeries_unit (g : ℕ) : hostSeries (unitHost g) = intervalSeries (g+1) := by
  induction g with
  | zero => simp [unitHost, intervalSeries]
  | succ g ih =>
      have hlast : lastPrefix 0 (unitHost (g+1)) = some (unitHost g) := by
        have hr : unitHost (g+1) = unitHost g ++ [1] := by
          simp [unitHost, List.replicate_succ']
        rw [hr, lastPrefix_snoc_of_lt _ (by decide : 0 < 1)]
      have hb : Bounded 1 (unitHost (g+1)) := by
        intro a ha
        rw [List.eq_of_mem_replicate ha]
      rw [hostSeries_recurrence _ hb, intervalSeries_succ]
      simp [hlast, ih]

theorem kernel_two : kernel 2 = X + (X : PowerSeries ℝ)^2 - 1 := by
  simp [kernel, Finset.sum_range_succ]

/-- Explicit gain of a binary unit gap. -/
theorem gain_unit_two (g : ℕ) :
    gain 2 (unitHost g) = X^(g+1) + X^2 * intervalSeries (g+1) := by
  have htel (r : ℕ) : (1-X) * intervalSeries r = 1 - (X : PowerSeries ℝ)^r := by
    induction r with
    | zero => simp [intervalSeries]
    | succ r ih =>
        rw [intervalSeries_succ, pow_succ']
        calc
          _ = (1-X) + X * ((1-X) * intervalSeries r) := by ring
          _ = _ := by rw [ih]; ring
  rw [gain, hostSeries_unit, kernel_two]
  calc
    _ = 1 - (1-X) * intervalSeries (g+1) + X^2 * intervalSeries (g+1) := by ring
    _ = _ := by rw [htel]; ring

/-- The binary split with a unit run on the right. -/
theorem binary_join (H : Word) (g : ℕ) (h : IsBinary H) :
    hostSeries (H ++ 2 :: unitHost g) =
      intervalSeries (g+1) + (X^(g+1) + X^2 * intervalSeries (g+1)) * hostSeries H := by
  rw [maximum_split_other 2 H _ h.bounded (unitHost_binary g).bounded,
    hostSeries_unit, gain_unit_two]

/-- Exact host series for one two with unit runs on either side. -/
theorem one_two_series (a b : ℕ) :
    hostSeries (gapHost [a,b]) =
      intervalSeries (a+b+2) + X^2 * intervalSeries (a+1) * intervalSeries (b+1) := by
  rw [show gapHost [a,b] = unitHost a ++ 2 :: unitHost b by simp [gapHost],
    binary_join _ _ (unitHost_binary a), hostSeries_unit,
    show a+b+2 = (b+1)+(a+1) by omega, intervalSeries_add (b+1) (a+1)]
  ring

/-- The gain factors into the unit-gap gains. -/
theorem gap_gain_product (gs : List ℕ) (h : gs ≠ []) :
    gain 2 (gapHost gs) = (gs.map fun a => gain 2 (unitHost a)).prod := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
      cases gs with
      | nil => simp [gapHost]
      | cons a as =>
          rw [gapHost_cons_cons, gain_product 2 _ _ (unitHost_binary g).bounded
            (gapHost_binary (a :: as)).bounded, ih (by simp)]
          rfl

theorem gap_series_perm {gs ls : List ℕ} (h : gs.Perm ls) :
    hostSeries (gapHost gs) = hostSeries (gapHost ls) := by
  by_cases hg : gs = []
  · subst gs
    have : ls = [] := h.nil_eq.symm
    subst ls
    rfl
  have hl : ls ≠ [] := by
    intro he
    subst ls
    exact hg h.symm.nil_eq.symm
  have hp := (h.map fun a => gain 2 (unitHost a)).prod_eq
  rw [← gap_gain_product gs hg, ← gap_gain_product ls hl, gain, gain,
    add_right_inj] at hp
  have hz : kernel 2 ≠ 0 := by
    intro h0
    have hc := congrArg (coeff (R := ℝ) 0) h0
    rw [kernel_two] at hc
    simp at hc
  exact mul_left_cancel₀ hz hp

end Vatter
