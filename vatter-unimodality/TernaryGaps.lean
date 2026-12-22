module

public import HighCoefficients
public import BinaryRatios
public import FailureSetup

/-! Binary gaps separated by a letter of capacity three. -/

@[expose] public section


namespace VatterTernary

open PowerSeries Vatter

/-- Reassemble a ternary host from its binary gaps, including empty gaps. -/
def joinGaps : List Word → Word
  | [] => []
  | [H] => H
  | H :: K :: gs => H ++ 3 :: joinGaps (K :: gs)

theorem joinGaps_snoc {gs : List Word} (hgs : gs ≠ []) (H : Word) :
    joinGaps (gs ++ [H]) = joinGaps gs ++ 3 :: H := by
  induction gs with
  | nil => contradiction
  | cons G gs ih =>
      cases gs with
      | nil => rfl
      | cons K ks =>
          have hh := ih (by simp)
          simp only [List.cons_append] at hh
          simp only [List.cons_append, joinGaps, List.append_assoc, hh]

theorem joinGaps_bounded {gs : List Word} (hgs : ∀ H ∈ gs, IsBinary H) :
    Bounded 3 (joinGaps gs) := by
  induction gs with
  | nil => simp [joinGaps, Bounded]
  | cons G gs ih =>
      have hG : Bounded 3 G := fun a ha => ((hgs G (by simp)).bounded a ha).trans (by omega)
      cases gs with
      | nil => exact hG
      | cons K ks =>
          exact List.forall_mem_append.mpr ⟨hG, List.forall_mem_cons.mpr
            ⟨le_rfl, ih (fun H h => hgs H (List.mem_cons_of_mem _ h))⟩⟩

theorem joinGaps_sum (gs : List Word) :
    (joinGaps gs).sum = (gs.map List.sum).sum + 3 * (gs.length - 1) := by
  induction gs with
  | nil => simp [joinGaps]
  | cons H gs ih =>
      cases gs with
      | nil => simp [joinGaps]
      | cons K ks =>
          simp only [joinGaps, List.sum_append, List.sum_cons, ih, List.length_cons,
            List.map_cons, Nat.add_sub_cancel]
          omega

theorem exists_joinGaps {Y : Word} (hYp : PositiveHost Y) (hY : Bounded 3 Y) :
    ∃ gs, gs ≠ [] ∧ (∀ H ∈ gs, IsBinary H) ∧ joinGaps gs = Y := by
  induction Y with
  | nil => exact ⟨[[]], by simp, by simp [IsBinary], rfl⟩
  | cons a Y ih =>
      obtain ⟨gs, hgs, hbin, hjoin⟩ := ih
        (fun x hx => hYp x (by simp [hx])) (fun x hx => hY x (by simp [hx]))
      cases gs with
      | nil => contradiction
      | cons H gs =>
          by_cases ha : a = 3
          · subst a
            refine ⟨[] :: H :: gs, by simp, ?_, by simpa [joinGaps] using hjoin⟩
            intro G hG
            rcases List.mem_cons.mp hG with rfl | hG
            · simp [IsBinary]
            · exact hbin G hG
          · have hp := hYp a (by simp)
            have hb := hY a (by simp)
            have hab : a = 1 ∨ a = 2 := by omega
            refine ⟨(a :: H) :: gs, by simp, ?_, ?_⟩
            · intro G hG
              rcases List.mem_cons.mp hG with rfl | hG
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hab
                · exact hbin H (by simp) x hx
              · exact hbin G (by simp [hG])
            · cases gs <;> simpa [joinGaps] using congrArg (List.cons a) hjoin

/-- A three requires at least two gaps. -/
theorem two_le_length_of_three {gs : List Word} (hgs : ∀ H ∈ gs, IsBinary H)
    (h : 3 ∈ joinGaps gs) : 2 ≤ gs.length := by
  cases gs with
  | nil => simp [joinGaps] at h
  | cons H gs =>
      cases gs with
      | nil => have := hgs H (by simp) 3 h; omega
      | cons K ks => simp

/-- The gain product over binary gaps at ceiling three. -/
theorem joinGaps_gain {gs : List Word} (hgs : gs ≠ [])
    (hbin : ∀ H ∈ gs, IsBinary H) :
    gain 3 (joinGaps gs) = (gs.map (gain 3)).prod := by
  induction gs with
  | nil => contradiction
  | cons H gs ih =>
      cases gs with
      | nil => simp [joinGaps]
      | cons K ks =>
          have htail : ∀ G ∈ K :: ks, IsBinary G := fun G hG => hbin G (by simp [hG])
          have hH : Bounded 3 H := fun a ha => ((hbin H (by simp)).bounded a ha).trans (by omega)
          rw [joinGaps, gain_product 3 _ _ hH (joinGaps_bounded htail),
            ih (by simp) htail]
          simp

/-- Permuting the ternary gaps preserves the total weight and the full rank series. -/
theorem joinGaps_perm {gs hs : List Word} (hp : gs.Perm hs)
    (hbin : ∀ H ∈ gs, IsBinary H) :
    (joinGaps gs).sum = (joinGaps hs).sum ∧
      hostSeries (joinGaps gs) = hostSeries (joinGaps hs) := by
  constructor
  · rw [joinGaps_sum, joinGaps_sum, hp.length_eq, (hp.map List.sum).sum_eq]
  · by_cases he : gs = []
    · subst gs
      rw [hp.nil_eq]
    · have he' : hs ≠ [] := by rintro rfl; exact he hp.eq_nil
      have hbin' : ∀ H ∈ hs, IsBinary H := fun H h => hbin H (hp.symm.subset h)
      have hg := (hp.map (gain 3)).prod_eq
      rw [← joinGaps_gain he hbin, ← joinGaps_gain he' hbin', gain, gain, add_right_inj] at hg
      have hK : kernel 3 ≠ 0 := by
        intro h
        have hc := congrArg (coeff (R := ℝ) 0) h
        simp at hc
      exact mul_left_cancel₀ hK hg

/-- Any given gap can be exposed at the end without changing the total or series. -/
theorem expose_gap_at_end {gs : List Word} {H : Word} (hH : H ∈ gs) (hgs : 2 ≤ gs.length)
    (hbin : ∀ K ∈ gs, IsBinary K) :
    ∃ hs, hs ≠ [] ∧ gs.Perm (hs ++ [H]) ∧
      (joinGaps gs).sum = (joinGaps hs ++ 3 :: H).sum ∧
      hostSeries (joinGaps gs) = hostSeries (joinGaps hs ++ 3 :: H) := by
  obtain ⟨us, vs, rfl⟩ := List.append_of_mem hH
  have hp : (us ++ H :: vs).Perm ((us ++ vs) ++ [H]) :=
    List.perm_middle.trans (List.perm_append_comm (l₁ := [H]) (l₂ := us ++ vs))
  have hn : us ++ vs ≠ [] := by
    intro he
    have hlen : (us ++ H :: vs).length = 1 := hp.length_eq.trans (by simp [he])
    omega
  obtain ⟨hweight, hseries⟩ := joinGaps_perm hp hbin
  rw [joinGaps_snoc hn] at hweight hseries
  exact ⟨us ++ vs, hn, hp, hweight, hseries⟩

end VatterTernary

#print axioms VatterTernary.exists_joinGaps
#print axioms VatterTernary.joinGaps_gain
#print axioms VatterTernary.joinGaps_perm
#print axioms VatterTernary.expose_gap_at_end

