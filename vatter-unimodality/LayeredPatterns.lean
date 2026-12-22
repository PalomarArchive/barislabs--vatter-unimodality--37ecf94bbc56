module

public import LayeredEncoding
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Card

/-! The exact correspondence between patterns and fitting compositions. -/

@[expose] public section


namespace Vatter

open scoped List

private theorem standardise_block_append {a : ℕ} {A S : List ℕ}
    (hA : A <+ (List.range a).reverse) :
    standardise (A ++ S.map (fun i => a+i)) =
      (List.range A.length).reverse ++ (standardise S).map (fun i => A.length+i) := by
  have hdec : ((List.range a).reverse).Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  have hsep : ∀ x ∈ A, ∀ y ∈ S.map (fun i => a+i), x<y := by
    intro x hx y hy
    have hlt : x < a := List.mem_range.mp (List.mem_reverse.mp (hA.subset hx))
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    omega
  rw [standardise_append_ordered A _ hsep, standardise_decreasing (hdec.sublist hA),
    standardise_map_shift]

/-- Every standardised sublist of a layered host comes from a fitting list. -/
theorem sublist_layerSeq_fits {X S : Word} (hS : S <+ layerSeq X) :
    ∃ U, Fits U X ∧ standardise S = layerSeq U := by
  induction X generalizing S with
  | nil =>
      obtain rfl : S = [] := List.sublist_nil.mp hS
      exact ⟨[], Fits.nil [], rfl⟩
  | cons a X ih =>
      change S <+ (List.range a).reverse ++ (layerSeq X).map (fun i => a+i) at hS
      obtain ⟨A,B,rfl,hA,hB⟩ := List.sublist_append_iff.mp hS
      obtain ⟨T,hT,rfl⟩ := List.sublist_map_iff.mp hB
      obtain ⟨U,hU,hstd⟩ := ih hT
      by_cases h0 : A = []
      · subst A
        exact ⟨U, Fits.skip a hU, by simpa using hstd⟩
      · have hd : 0 < A.length := List.length_pos_iff.mpr h0
        have hcap : A.length ≤ a := by simpa using hA.length_le
        refine ⟨A.length :: U, Fits.take hd hcap hU, ?_⟩
        rw [standardise_block_append hA, hstd]
        rfl

/-- Every fitting list is realised by standardising a sublist of the layered host. -/
theorem fits_layerSeq_sublist {U X : Word} (hU : Fits U X) :
    ∃ S, S <+ layerSeq X ∧ standardise S = layerSeq U := by
  induction hU with
  | nil X => exact ⟨[], List.nil_sublist _, rfl⟩
  | skip a hU ih =>
      obtain ⟨S,hS,hstd⟩ := ih
      refine ⟨S.map (fun i => a+i), ?_, by simpa using hstd⟩
      exact List.sublist_append_of_sublist_right (hS.map (fun i => a+i))
  | @take d a U X hd hda hU ih =>
      obtain ⟨S,hS,hstd⟩ := ih
      have hA : (List.range d).reverse <+ (List.range a).reverse :=
        (List.range_sublist.mpr hda).reverse
      refine ⟨(List.range d).reverse ++ S.map (fun i => a+i), hA.append (hS.map _), ?_⟩
      rw [standardise_block_append hA, List.length_reverse, List.length_range, hstd]
      rfl

/-- The standardisation of a sublist is a permutation of the initial interval. -/
theorem standardise_sublist_layerSeq_perm_range {X S : Word} (hS : S <+ layerSeq X) :
    (standardise S).Perm (List.range S.length) := by
  obtain ⟨U, _, hstd⟩ := sublist_layerSeq_fits hS
  have hlen := congrArg List.length hstd
  simp only [length_standardise, layerSeq_length] at hlen
  rw [hstd, hlen]
  exact layerSeq_perm_range U

/-- All distinct standardised subsequences of the specified length. -/
def layeredPatterns (P : List ℕ) (k : ℕ) : Finset (List ℕ) :=
  (P.sublistsLen k).toFinset.image standardise

theorem mem_layeredPatterns {P A : List ℕ} {k : ℕ} :
    A ∈ layeredPatterns P k ↔ ∃ S, S <+ P ∧ S.length = k ∧ standardise S = A := by
  simp only [layeredPatterns, Finset.mem_image, List.mem_toFinset, List.mem_sublistsLen, and_assoc]

/-- Exact equality of the pattern set and the layered images of fitting words. -/
theorem layeredPatterns_eq_image (X : Word) (k : ℕ) :
    layeredPatterns (layerSeq X) k = (wordsOfWeight X k).image layerSeq := by
  ext A
  rw [mem_layeredPatterns, Finset.mem_image]
  constructor
  · rintro ⟨S,hS,hk,rfl⟩
    obtain ⟨U,hU,hstd⟩ := sublist_layerSeq_fits hS
    have hl := congrArg List.length hstd
    rw [length_standardise, layerSeq_length, hk] at hl
    exact ⟨U, mem_wordsOfWeight.mpr ⟨hU, hl.symm⟩, hstd.symm⟩
  · rintro ⟨U,hU,rfl⟩
    obtain ⟨hfit,hk⟩ := mem_wordsOfWeight.mp hU
    obtain ⟨S,hS,hstd⟩ := fits_layerSeq_sublist hfit
    have hl := congrArg List.length hstd
    rw [length_standardise, layerSeq_length, hk] at hl
    exact ⟨S,hS,hl,hstd⟩

theorem layeredPatterns_zero (P : List ℕ) : layeredPatterns P 0 = {[]} := by
  simp [layeredPatterns, standardise]

/-- Equality of the natural rank counts, including the empty pattern. -/
theorem layeredPatterns_card (X : Word) (k : ℕ) :
    (layeredPatterns (layerSeq X) k).card = (wordsOfWeight X k).card := by
  rw [layeredPatterns_eq_image]
  apply Finset.card_image_of_injOn
  apply layerSeq_injOn_positive.mono
  intro U hU
  exact fun _ ha => (mem_wordsOfWeight.mp hU).1.pos_of_mem ha

/-- The nonzero pattern counts run from zero through the length of the host. -/
theorem layeredPatterns_pos_iff (X : Word) (k : ℕ) :
    0 < (layeredPatterns (layerSeq X) k).card ↔ k ≤ (layerSeq X).length := by
  rw [layeredPatterns_card, layerSeq_length, ← profile_pos_iff X k, profile_eq_card]
  exact Nat.cast_pos.symm

/-- A natural count sequence increases weakly up to a peak and decreases weakly afterwards. -/
def NatRankUnimodal (f : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, (∀ i < m, f i ≤ f (i+1)) ∧ ∀ i ≥ m, f (i+1) ≤ f i

/-- The natural peak condition is preserved, with exactly the same peaks. -/
theorem layeredPatterns_unimodal_iff (X : Word) :
    NatRankUnimodal (fun k => (layeredPatterns (layerSeq X) k).card) ↔
      RankUnimodal (profile (some X)) := by
  simp only [NatRankUnimodal, RankUnimodal, layeredPatterns_card, profile_eq_card, Nat.cast_le]

/-- A layered permutation consists of decreasing blocks of positive lengths. -/
def LayeredPermutation (P : List ℕ) : Prop :=
  ∃ X : Word, PositiveHost X ∧ layerSeq X = P

/-- A layered downset with unimodal counts has a peak within the host's length. -/
theorem layered_peak_le_length {P : List ℕ} (hP : LayeredPermutation P)
    (h : NatRankUnimodal (fun k => (layeredPatterns P k).card)) :
    ∃ m ≤ P.length,
      (∀ k < m, (layeredPatterns P k).card ≤ (layeredPatterns P (k+1)).card) ∧
      ∀ k ≥ m, (layeredPatterns P (k+1)).card ≤ (layeredPatterns P k).card := by
  obtain ⟨X, _, rfl⟩ := hP
  obtain ⟨m, hinc, hdec⟩ := h
  have hm : m ≤ (layerSeq X).length := by
    by_contra! hlt
    have hu := hinc _ hlt
    have hv := (layeredPatterns_pos_iff X _).mpr le_rfl
    have hz := (layeredPatterns_pos_iff X ((layerSeq X).length+1)).not.mpr (by omega)
    exact hz (hv.trans_le hu)
  exact ⟨m, hm, hinc, hdec⟩

/-- The layered downset inherits the ordinary composition theorem. -/
theorem layered_unimodal_of_ordinary {P : List ℕ} (hP : LayeredPermutation P)
    (hO : ∀ X : Word, PositiveHost X → OrdinaryCondition X) :
    NatRankUnimodal (fun k => (layeredPatterns P k).card) := by
  obtain ⟨X,hX,rfl⟩ := hP
  exact (layeredPatterns_unimodal_iff X).mpr (unimodal_of_ordinary X (hO X hX))

end Vatter

#print axioms Vatter.sublist_layerSeq_fits
#print axioms Vatter.fits_layerSeq_sublist
#print axioms Vatter.standardise_sublist_layerSeq_perm_range
#print axioms Vatter.layeredPatterns_eq_image
#print axioms Vatter.layeredPatterns_zero
#print axioms Vatter.layeredPatterns_card
#print axioms Vatter.layeredPatterns_pos_iff
#print axioms Vatter.layered_peak_le_length
#print axioms Vatter.layeredPatterns_unimodal_iff
#print axioms Vatter.layered_unimodal_of_ordinary

