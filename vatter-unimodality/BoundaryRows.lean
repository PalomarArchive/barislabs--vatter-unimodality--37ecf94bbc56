module

public import BoundaryFormulas
public import Mathlib.Tactic.IntervalCases

/-! The small integer rows and rational inequalities in Section 6.4. -/

@[expose] public section


namespace VatterBoundaryArm

open VatterSigns

/-- Integer part of the previous cumulative ratio times the last rank. -/
def nextRankLimit (h : List ℕ) : ℕ :=
  h.sum * rankAt h (h.length - 1) / (h.take (h.length - 1)).sum

/-- List all positive prefixes with the preceding-ratio upper guards. -/
def boundaryPrefixes : ℕ → List (List ℕ)
  | 0 => [[1, 1, 2]]
  | n + 1 => (boundaryPrefixes n).flatMap fun h =>
      (List.range' 1 (nextRankLimit h)).map fun k => h ++ [k]

abbrev ordinaryRow (h : List ℕ) (i : ℕ) : Prop :=
  rankAt h i ≤ rankAt h (i-1) →
    rankAt h (i-1) * rankAt h (i+1) ≤ rankAt h i ^ 2

/-- At the final rank the upper guard is an equality after flooring. -/
def floorRows (M : ℕ) : List (List ℕ) :=
  (boundaryPrefixes (M-2)).filterMap fun h =>
    let a := nextRankLimit h
    let q := h ++ [a]
    if 0 < a ∧ a < h.sum ∧ (List.range' 2 (M-1)).all (fun i => decide (ordinaryRow q i))
    then some q else none

/-- Rational form of the gain entry in the selected boundary formulas. -/
def rowGain (M : ℕ) (h : List ℕ) (i : ℕ) : ℚ :=
  (((h.drop (i-M)).take (min i M)).sum : ℚ) - rankAt h i

def rowCost (M : ℕ) (h : List ℕ) (b : ℚ) : ℚ :=
  rowGain M h M + b * rowGain M h (M-1) + b^2 * rowGain M h (M-2)

abbrev pairedRow (M : ℕ) (h : List ℕ) : Prop :=
  let B := rowGain M h M
  let W := rowGain M h (M-1)
  let V := rowGain M h (M-2)
  let C := rowGain M h (M+1)
  let r := (1 + prefixRate M h) / 2
  let d : ℚ := 27 / 40
  (B = 1 ∧ C = 1) ∨ (4 ≤ M ∧ r*B + max 0 (r*W-d*B) + max 0 (r*V-d*W) ≤ C)

abbrev singleRow (M : ℕ) (h : List ℕ) : Prop :=
  let lo := boundaryLower M h
  lo ≤ boundaryTop M →
    (largestWindow M h - lo) * rowCost M h lo ≤ rowGain M h (M+1)

private abbrev rowSigns (M : ℕ) (h : List ℕ) := pairedRow M h ∧ singleRow M h

/-- The exact rational front inequalities hold on every computed floor row. -/
theorem checked_floor_row {M : ℕ} {h : List ℕ} (hM : 3 ≤ M) (hM' : M ≤ 5)
    (hr : h ∈ floorRows M) : pairedRow M h ∧ singleRow M h := by
  have signs : (floorRows M).all (fun u => decide (rowSigns M u)) = true := by
    interval_cases M <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp signs h hr)

/-- The computed rows are exactly the thirty-four rows printed in the paper. -/
theorem floor_rows_exact :
    floorRows 3 ++ floorRows 4 ++ floorRows 5 = [
  [1, 1, 2, 3, 5],
  [1, 1, 2, 2, 2, 2],
  [1, 1, 2, 3, 4, 6],
  [1, 1, 2, 3, 5, 8],
  [1, 1, 2, 4, 5, 8],
  [1, 1, 2, 4, 6, 10],
  [1, 1, 2, 4, 7, 13],
  [1, 1, 2, 2, 2, 2, 2],
  [1, 1, 2, 3, 3, 3, 3],
  [1, 1, 2, 3, 4, 5, 7],
  [1, 1, 2, 3, 4, 6, 9],
  [1, 1, 2, 3, 5, 6, 9],
  [1, 1, 2, 3, 5, 7, 11],
  [1, 1, 2, 3, 5, 8, 13],
  [1, 1, 2, 4, 5, 6, 8],
  [1, 1, 2, 4, 5, 7, 10],
  [1, 1, 2, 4, 5, 8, 12],
  [1, 1, 2, 4, 6, 7, 10],
  [1, 1, 2, 4, 6, 8, 12],
  [1, 1, 2, 4, 6, 9, 14],
  [1, 1, 2, 4, 6, 10, 17],
  [1, 1, 2, 4, 7, 8, 12],
  [1, 1, 2, 4, 7, 9, 14],
  [1, 1, 2, 4, 7, 10, 16],
  [1, 1, 2, 4, 7, 11, 19],
  [1, 1, 2, 4, 7, 12, 21],
  [1, 1, 2, 4, 7, 13, 24],
  [1, 1, 2, 4, 8, 9, 14],
  [1, 1, 2, 4, 8, 10, 16],
  [1, 1, 2, 4, 8, 11, 18],
  [1, 1, 2, 4, 8, 12, 21],
  [1, 1, 2, 4, 8, 13, 23],
  [1, 1, 2, 4, 8, 14, 26],
  [1, 1, 2, 4, 8, 15, 29]] := by
  decide +kernel

end VatterBoundaryArm

#print axioms VatterBoundaryArm.checked_floor_row

#print axioms VatterBoundaryArm.floor_rows_exact
