module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Rat.Cast.Order

/-!
# Exact counts of fitting words

Reading from the left gives the first-eligible-position recurrence. Reversing the
host and the output gives the last-eligible-position interpretation in the manuscript.
-/

@[expose] public section


namespace Vatter

abbrev Word := List ℕ

/-- Select increasing positions, with each selected capacity at least the output part. -/
inductive Fits : Word → Word → Prop
  | nil (X) : Fits [] X
  | skip {U X} (a : ℕ) : Fits U X → Fits U (a :: X)
  | take {d a U X} : 0 < d → d ≤ a → Fits U X → Fits (d :: U) (a :: X)

/-- Fitting is exactly a coordinatewise comparison with a subsequence of the host. -/
theorem fits_iff_sublist {U X : Word} :
    Fits U X ↔ ∃ V, List.Sublist V X ∧ List.Forall₂ (fun d c => 0 < d ∧ d ≤ c) U V := by
  constructor
  · intro h
    induction h with
    | nil X => exact ⟨[], List.nil_sublist X, .nil⟩
    | skip a _ ih =>
        obtain ⟨V, hV, hcmp⟩ := ih
        exact ⟨V, hV.cons a, hcmp⟩
    | take hd hda _ ih =>
        obtain ⟨V, hV, hcmp⟩ := ih
        exact ⟨_, hV.cons_cons _, .cons ⟨hd, hda⟩ hcmp⟩
  · rintro ⟨V, hV, hcmp⟩
    induction hV generalizing U with
    | slnil =>
        cases hcmp
        exact .nil []
    | cons a _ ih => exact .skip a (ih hcmp)
    | cons_cons a _ ih =>
        cases hcmp with
        | cons hdc hs => exact .take hdc.1 hdc.2 (ih hs)

/-- Finite set of output words, counting an output only once. -/
def words : Word → Finset Word
  | [] => {[]}
  | a :: X => words X ∪ (Finset.range a).biUnion fun d =>
      (words X).image (List.cons (d + 1))

/-- Membership counts each output once, independently of its embedding. -/
theorem mem_words {U X : Word} : U ∈ words X ↔ Fits U X := by
  induction X generalizing U with
  | nil =>
      constructor
      · intro h
        have : U = [] := by simpa [words] using h
        subst U
        exact .nil []
      · intro h
        cases h
        simp [words]
  | cons a X ih =>
      simp only [words, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, ih]
      constructor
      · rintro (h | ⟨d, hd, V, hV, rfl⟩)
        · exact .skip a h
        · exact .take (by omega) (by omega) hV
      · intro h
        cases h with
        | nil =>
            exact Or.inl (.nil X)
        | skip _ h => exact Or.inl h
        | take hd hda h =>
            obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
            exact Or.inr ⟨d, by omega, _, h, rfl⟩

theorem Fits.pos_of_mem {U X : Word} (h : Fits U X) {a : ℕ} (ha : a ∈ U) : 0 < a := by
  induction h with
  | nil => simp at ha
  | skip _ _ ih => exact ih ha
  | take hd _ _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hd
      · exact ih ha

theorem fits_of_suffix {U X Y : Word} (h : X <:+ Y) (fit : Fits U X) : Fits U Y := by
  obtain ⟨P, rfl⟩ := h
  induction P with
  | nil => exact fit
  | cons a P ih => exact .skip a ih

theorem fits_append {U V X Y : Word} (h : Fits U X) (k : Fits V Y) :
    Fits (U ++ V) (X ++ Y) := by
  induction h with
  | nil X => exact fits_of_suffix ⟨X, rfl⟩ k
  | skip a _ ih => exact .skip a ih
  | take hd hda _ ih => exact .take hd hda ih

theorem Fits.reverse {U X : Word} (h : Fits U X) : Fits U.reverse X.reverse := by
  induction h with
  | nil X => exact .nil _
  | skip a _ ih =>
      simpa using fits_append ih (Fits.nil [a])
  | take hd hda _ ih =>
      simpa using fits_append ih (Fits.take hd hda (Fits.nil []))

/-- The suffix after the first position for the part d + 1, if it exists. -/
def column (d : ℕ) : Word → Option Word
  | [] => none
  | a :: X => if d < a then some X else column d X

/-- A present column removes exactly the first eligible position and its predecessors. -/
theorem column_eq_some_iff (d : ℕ) (X Y : Word) :
    column d X = some Y ↔
      ∃ (P : Word) (a : ℕ), X = P ++ a :: Y ∧ (∀ b ∈ P, b ≤ d) ∧ d < a := by
  induction X with
  | nil => simp [column]
  | cons b X ih =>
      by_cases hb : d < b
      · simp only [column, hb, ite_true, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨[], b, rfl, by simp, hb⟩
        · rintro ⟨P, a, heq, hP, ha⟩
          cases P with
          | nil => exact (List.cons.inj heq).2
          | cons p P =>
              have he : b = p := (List.cons.inj heq).1
              exact (not_le_of_gt hb (he ▸ hP p List.mem_cons_self)).elim
      · rw [column, ite_eq_right hb, ih]
        constructor
        · rintro ⟨P, a, rfl, hP, ha⟩
          refine ⟨b :: P, a, rfl, ?_, ha⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact le_of_not_gt hb
          · exact hP c hc
        · rintro ⟨P, a, heq, hP, ha⟩
          cases P with
          | nil => exact (hb ((List.cons.inj heq).1 ▸ ha)).elim
          | cons p P =>
              exact ⟨P, a, (List.cons.inj heq).2,
                fun c hc => hP c (List.mem_cons_of_mem _ hc), ha⟩

theorem column_suffix {d : ℕ} {X Y : Word} (h : column d X = some Y) : Y <:+ X := by
  obtain ⟨P, a, rfl, _, _⟩ := (column_eq_some_iff d X Y).mp h
  exact ⟨P ++ [a], by simp⟩

/-- Suffix inclusion, with the absent column before every actual suffix. -/
def ColumnLE (A B : Option Word) : Prop :=
  ∀ U, A = some U → ∃ V, B = some V ∧ U <:+ V

theorem column_order {d e : ℕ} (h : e ≤ d) (X : Word) :
    ColumnLE (column d X) (column e X) := by
  induction X with
  | nil => simp [ColumnLE, column]
  | cons a X ih =>
      by_cases he : e < a
      · intro U hU
        refine ⟨X, by simp [column, he], ?_⟩
        by_cases hd : d < a
        · have : X = U := by simpa [column, hd] using hU
          subst U
          exact ⟨[], rfl⟩
        · exact column_suffix (by simpa [column, hd] using hU)
      · have hd : ¬d < a := by omega
        simpa [column, he, hd] using ih

/-- A fixed first part may always use its earliest eligible position. -/
theorem fits_cons_iff (d : ℕ) (U X : Word) :
    Fits ((d + 1) :: U) X ↔ ∃ V, column d X = some V ∧ Fits U V := by
  induction X with
  | nil =>
      constructor
      · intro h
        cases h
      · simp [column]
  | cons a X ih =>
      by_cases hd : d < a
      · simp only [column, hd, ite_true, Option.some.injEq, exists_eq_left']
        constructor
        · intro h
          cases h with
          | skip _ h =>
              obtain ⟨V, hV, h⟩ := ih.mp h
              exact fits_of_suffix (column_suffix hV) h
          | take _ _ h => exact h
        · exact Fits.take (by omega) (by omega)
      · simp only [column, hd, ite_false, ← ih]
        constructor
        · intro h
          cases h with
          | skip _ h => exact h
          | take _ hda _ => omega
        · exact Fits.skip a

/-- The finite set of fitting words of weight at most n. -/
def wordsAtMost (X : Word) (n : ℕ) : Finset Word :=
  (words X).filter fun U => U.sum ≤ n

theorem mem_wordsAtMost {U X : Word} {n : ℕ} :
    U ∈ wordsAtMost X n ↔ Fits U X ∧ U.sum ≤ n := by
  simp [wordsAtMost, mem_words]

def columnWords (X : Option Word) (n : ℕ) : Finset Word :=
  X.elim ∅ fun U => wordsAtMost U n

/-- Cumulative cardinality, with an absent column assigned zero. -/
def cum (X : Option Word) (n : ℕ) : ℚ := (columnWords X n).card

private def fibre (X : Word) (n d : ℕ) : Finset Word :=
  (columnWords (column d X) (n - 1 - d)).image (List.cons (d + 1))

private theorem mem_fibre_iff {X U : Word} {n d : ℕ} (hd : d < n) :
    U ∈ fibre X n d ↔ U.head? = some (d + 1) ∧ U ∈ wordsAtMost X n := by
  cases U with
  | nil => simp [fibre]
  | cons a U =>
      cases hcol : column d X with
      | none =>
          constructor
          · simp [fibre, hcol, columnWords]
          · rintro ⟨ha, hm⟩
            have ha' : a = d + 1 := by simpa using ha
            subst a
            obtain ⟨V, hV, _⟩ := (fits_cons_iff d U X).mp (mem_wordsAtMost.mp hm).1
            simp [hcol] at hV
      | some V =>
          simp only [fibre, hcol, columnWords, Option.elim_some, Finset.mem_image,
            List.cons.injEq, List.head?, Option.some.injEq, mem_wordsAtMost, List.sum_cons]
          constructor
          · rintro ⟨W, ⟨hW, hw⟩, rfl, rfl⟩
            exact ⟨rfl, (fits_cons_iff d W X).mpr ⟨V, hcol, hW⟩, by omega⟩
          · rintro ⟨rfl, hU, hw⟩
            obtain ⟨Z, hZ, hfit⟩ := (fits_cons_iff d U X).mp hU
            have : V = Z := Option.some.inj (hcol.symm.trans hZ)
            subst Z
            exact ⟨U, ⟨hfit, by omega⟩, rfl, rfl⟩

/-- Partition by first part, with a separate contribution from the empty word. -/
theorem cum_recurrence (X : Word) (n : ℕ) :
    cum (some X) n =
      1 + ∑ d ∈ Finset.range n, cum (column d X) (n - 1 - d) := by
  have hdis : ((Finset.range n : Finset ℕ) : Set ℕ).PairwiseDisjoint (fibre X n) := by
    intro d hd e he hne
    change Disjoint (fibre X n d) (fibre X n e)
    rw [Finset.disjoint_left]
    intro U hdU heU
    have hd' := (mem_fibre_iff (Finset.mem_range.mp hd)).mp hdU
    have he' := (mem_fibre_iff (Finset.mem_range.mp he)).mp heU
    have := Option.some.inj (hd'.1.symm.trans he'.1)
    exact hne (by omega)
  have hnil : [] ∉ (Finset.range n).biUnion (fibre X n) := by
    intro h
    obtain ⟨d, hd, hm⟩ := Finset.mem_biUnion.mp h
    have := (mem_fibre_iff (Finset.mem_range.mp hd)).mp hm
    simp at this
  have hpart : wordsAtMost X n = insert [] ((Finset.range n).biUnion (fibre X n)) := by
    ext U
    simp only [Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · intro hm
      cases U with
      | nil => exact Or.inl rfl
      | cons a U =>
          have hp : 0 < a := (mem_wordsAtMost.mp hm).1.pos_of_mem List.mem_cons_self
          have hw := (mem_wordsAtMost.mp hm).2
          have ha : a - 1 < n := by simp only [List.sum_cons] at hw; omega
          exact Or.inr ⟨a - 1, Finset.mem_range.mpr ha,
            (mem_fibre_iff ha).mpr ⟨by simp; omega, hm⟩⟩
    · rintro (rfl | ⟨d, hd, hm⟩)
      · exact mem_wordsAtMost.mpr ⟨.nil X, by simp⟩
      · exact ((mem_fibre_iff (Finset.mem_range.mp hd)).mp hm).2
  simp only [cum, columnWords, Option.elim_some, hpart,
    Finset.card_insert_of_notMem hnil, Finset.card_biUnion hdis, fibre,
    Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
    Nat.cast_add, Nat.cast_one,
    Nat.cast_sum]
  ac_rfl

end Vatter
