module

public import FailureSetup

/-! Block encoding and standardisation for the layered-permutation formulation. -/

@[expose] public section


namespace Vatter

/-- The zero-based layered list with decreasing blocks of the prescribed lengths. -/
def layerSeq : Word → List ℕ
  | [] => []
  | a :: X => (List.range a).reverse ++ (layerSeq X).map (fun i => a + i)

/-- Standardisation assigns to each entry the number of entries strictly below it. -/
def standardise (L : List ℕ) : List ℕ :=
  L.map fun a => (L.filter fun b => b < a).length

@[simp] theorem length_standardise (L : List ℕ) : (standardise L).length = L.length := by
  simp [standardise]

/-- Every layered list uses exactly the values from zero to one below its weight. -/
theorem layerSeq_perm_range (X : Word) : (layerSeq X).Perm (List.range X.sum) := by
  induction X with
  | nil => simp [layerSeq]
  | cons a X ih =>
      rw [layerSeq, List.sum_cons, List.range_add]
      exact (List.reverse_perm _).append (ih.map (a + ·))

@[simp] theorem layerSeq_length (X : Word) : (layerSeq X).length = X.sum := by
  simpa only [List.length_range] using (layerSeq_perm_range X).length_eq

private theorem layerSeq_head {a : ℕ} (X : Word) (ha : 0 < a) :
    (layerSeq (a :: X)).head? = some (a-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp [layerSeq, List.range_succ, List.reverse_append]

/-- Positive parts are recoverable from the layered list. -/
theorem layerSeq_injOn_positive : Set.InjOn layerSeq {X | PositiveHost X} := by
  intro X hx Y hy hxy
  change PositiveHost X at hx
  change PositiveHost Y at hy
  induction X generalizing Y with
  | nil =>
      cases Y with
      | nil => rfl
      | cons a Y =>
          have h := layerSeq_head Y (hy a (by simp))
          rw [← hxy] at h
          contradiction
  | cons a X ih =>
      obtain ⟨ha, hxTail⟩ := List.forall_mem_cons.mp hx
      cases Y with
      | nil =>
          have h := layerSeq_head X ha
          rw [hxy] at h
          contradiction
      | cons b Y =>
          obtain ⟨hb, hyTail⟩ := List.forall_mem_cons.mp hy
          have hh := congrArg List.head? hxy
          rw [layerSeq_head X ha, layerSeq_head Y hb, Option.some.injEq] at hh
          obtain rfl : a = b := by omega
          rw [layerSeq, layerSeq, List.append_cancel_left_eq, List.map_inj_right (by omega)] at hxy
          rw [ih hxy hxTail hyTail]

@[simp] theorem standardise_map_shift (a : ℕ) (L : List ℕ) :
    standardise (L.map fun i => a+i) = standardise L := by
  unfold standardise
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  simp [List.filter_map, Function.comp_def]

/-- With every left entry below every right entry, standardisation forms a direct sum. -/
theorem standardise_append_ordered (A B : List ℕ) (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    standardise (A ++ B) = standardise A ++ (standardise B).map (fun i => A.length+i) := by
  unfold standardise
  rw [List.map_append, List.map_map]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro a ha
    have hz : (B.filter fun x => x<a) = [] :=
      List.filter_eq_nil_iff.mpr (fun b hb => by simp [not_lt_of_ge (h a ha b hb).le])
    simp [List.filter_append, hz]
  · apply List.map_congr_left
    intro b hb
    have hall : (A.filter fun x => x<b) = A :=
      List.filter_eq_self.mpr (fun a ha => by simpa using h a ha b hb)
    simp [List.filter_append, hall]

/-- A strictly decreasing list standardises to the reverse of the initial interval. -/
theorem standardise_decreasing {A : List ℕ} (h : A.Pairwise (· > ·)) :
    standardise A = (List.range A.length).reverse := by
  induction A with
  | nil => simp [standardise]
  | cons a A ih =>
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp h
      have hh : (A.filter fun x => x<a) = A :=
        List.filter_eq_self.mpr (fun b hb => by simpa using hfirst b hb)
      have ht : A.map (fun b => ((a :: A).filter fun c => c<b).length) = standardise A := by
        apply List.map_congr_left
        intro b hb
        simp [not_lt_of_ge (hfirst b hb).le]
      change ((a :: A).filter fun x => x<a).length ::
          A.map (fun b => ((a :: A).filter fun c => c<b).length) =
        (List.range (a :: A).length).reverse
      rw [ht, ih htail, List.length_cons, List.range_succ, List.reverse_append]
      simp [hh]

end Vatter

#print axioms Vatter.layerSeq_perm_range
#print axioms Vatter.layerSeq_injOn_positive
#print axioms Vatter.standardise_append_ordered
#print axioms Vatter.standardise_decreasing

