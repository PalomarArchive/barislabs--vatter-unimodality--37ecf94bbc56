module

public import FallVectorBasics

/-!
# The exact ordinary and filtered vectors

The fixed rows follow by multiplying out the maximum formula. Repeated
rows are proved over an arbitrary interval length.
-/

@[expose] public section


namespace Vatter

open PowerSeries

theorem vectorSeries_append (p s : List ℤ) :
    vectorSeries (p++s) = vectorSeries p + X^p.length * vectorSeries s := by
  induction p with
  | nil => simp
  | cons a p ih =>
      simp only [List.cons_append, vectorSeries_cons, ih, List.length_cons, pow_succ']
      ring

theorem vectorSeries_replicate (a : ℤ) (n : ℕ) :
    vectorSeries (List.replicate n a) = C (a : ℝ) * intervalSeries n := by
  induction n with
  | zero => simp [intervalSeries]
  | succ n ih =>
      rw [List.replicate_succ, vectorSeries_cons, ih, intervalSeries_succ]
      ring

theorem interval_tel (n : ℕ) : (1-X)*intervalSeries n = 1-(X : PowerSeries ℝ)^n := by
  induction n with
  | zero => simp [intervalSeries]
  | succ n ih =>
      rw [intervalSeries_succ, pow_succ']
      calc
        _ = (1-X) + X*((1-X)*intervalSeries n) := by ring
        _ = _ := by rw [ih]; ring

theorem vectorSeries_repeat (p s : List ℤ) (a : ℤ) (k : ℕ) :
    vectorSeries (p++List.replicate k a++s) =
      vectorSeries (p++s) + X^p.length * (C (a : ℝ) - (1-X)*vectorSeries s) *
        intervalSeries k := by
  rw [List.append_assoc, vectorSeries_append p, vectorSeries_append p,
    vectorSeries_append (List.replicate k a) s, vectorSeries_replicate, List.length_replicate]
  calc
    _ = vectorSeries p + X^p.length*vectorSeries s +
        X^p.length * (C (a : ℝ)*intervalSeries k - ((1-X)*intervalSeries k)*vectorSeries s) := by
      rw [interval_tel]
      ring
    _ = _ := by ring

private noncomputable def gapFormula : List ℕ → PowerSeries ℝ
  | [] => 1
  | [g] => intervalSeries (g+1)
  | g::a::s => intervalSeries (g+1) +
      (X^(g+1) + X^2*intervalSeries (g+1))*gapFormula (a::s)

private theorem hostSeries_gapFormula (gs : List ℕ) : hostSeries (gapHost gs) = gapFormula gs := by
  induction gs with
  | nil => exact hostSeries_empty
  | cons g gs ih =>
      cases gs with
      | nil => simpa [gapHost, gapFormula] using hostSeries_unit g
      | cons a s =>
          rw [gapHost_cons_cons, maximum_split 2 _ _ (unitHost_binary g).bounded
            (gapHost_binary (a::s)).bounded, hostSeries_unit, gain_unit_two, ih]
          rfl

/-- The eight gap patterns making up the seven rows of Appendix B. -/
inductive FallRow
  | zeroOne | oneOne | oneLarge (k : ℕ) | zeroZeroOne | zeroOneOne
  | oneOneOne | zeroOneOneOne | oneOneOneOne
  deriving DecidableEq

def FallRow.gaps : FallRow → List ℕ
  | .zeroOne => [0,1]
  | .oneOne => [1,1]
  | .oneLarge k => [1,k+2]
  | .zeroZeroOne => [0,0,1]
  | .zeroOneOne => [0,1,1]
  | .oneOneOne => [1,1,1]
  | .zeroOneOneOne => [0,1,1,1]
  | .oneOneOneOne => [1,1,1,1]

def FallRow.offset : FallRow → ℕ
  | .oneOneOne | .zeroOneOneOne | .oneOneOneOne => 2
  | _ => 1

def FallRow.ordinary : FallRow → List ℤ
  | .zeroOne => [1,1,2,1]
  | .oneOne => [1,1,2,3,1]
  | .oneLarge k => [1,1,2] ++ List.replicate (k+2) 3 ++ [1]
  | .zeroZeroOne => [1,1,2,3,3,1]
  | .zeroOneOne => [1,1,2,3,5,4,1]
  | .oneOneOne => [1,1,2,3,5,8,5,1]
  | .zeroOneOneOne => [1,1,2,3,5,8,13,13,6,1]
  | .oneOneOneOne => [1,1,2,3,5,8,13,21,18,7,1]

def FallRow.filtered : FallRow → List ℤ
  | .zeroOne => [2,0,3,-1,0,1]
  | .oneOne => [2,0,3,3,-2,1,1]
  | .oneLarge k => [2,0,3,3,2] ++ List.replicate k 3 ++ [-1,1,1]
  | .zeroZeroOne => [2,0,3,3,2,-1,1,1]
  | .zeroOneOne => [2,0,3,3,6,1,-1,2,1]
  | .oneOneOne => [2,0,3,3,6,9,-1,0,3,1]
  | .zeroOneOneOne => [2,0,3,3,6,9,15,8,-1,3,4,1]
  | .oneOneOneOne => [2,0,3,3,6,9,15,24,7,-1,6,5,1]

private theorem ordinary_one_large (k : ℕ) :
    hostSeries (gapHost (FallRow.gaps (.oneLarge k))) =
      vectorSeries (FallRow.ordinary (.oneLarge k)) := by
  change hostSeries (gapHost [1,k+2]) = vectorSeries ([1,1,2] ++ List.replicate (k+2) 3 ++ [1])
  rw [one_two_series, vectorSeries_repeat]
  rw [show 1+(k+2)+2 = 5+k by omega, show k+2+1 = 3+k by omega,
    intervalSeries_add 5 k, intervalSeries_add 3 k,
    show k+2 = 2+k by omega, intervalSeries_add 2 k]
  norm_num [intervalSeries, Finset.sum_range_succ, map_ofNat]
  ring

theorem FallRow.ordinary_eq (row : FallRow) :
    hostSeries (gapHost row.gaps) = vectorSeries row.ordinary := by
  cases row
  case oneLarge k => exact ordinary_one_large k
  all_goals
    rw [hostSeries_gapFormula]
    norm_num [FallRow.gaps, FallRow.ordinary, gapFormula, intervalSeries,
      Finset.sum_range_succ, map_ofNat]
    ring

private theorem filtered_one_large (k : ℕ) :
    fallSeries (gapHost (FallRow.gaps (.oneLarge k))) =
      vectorSeries (FallRow.filtered (.oneLarge k)) := by
  change fallKernel * hostSeries (gapHost [1,k+2]) =
    vectorSeries ([2,0,3,3,2] ++ List.replicate k 3 ++ [-1,1,1])
  rw [one_two_series, vectorSeries_repeat,
    show 1+(k+2)+2 = 5+k by omega, show k+2+1 = 3+k by omega,
    intervalSeries_add 5 k, intervalSeries_add 3 k]
  norm_num [fallKernel, intervalSeries, Finset.sum_range_succ, map_ofNat]
  ring

theorem FallRow.filtered_eq (row : FallRow) :
    fallSeries (gapHost row.gaps) = vectorSeries row.filtered := by
  cases row
  case oneLarge k => exact filtered_one_large k
  all_goals
    rw [fallSeries, hostSeries_gapFormula]
    norm_num [fallKernel, FallRow.gaps, FallRow.filtered, gapFormula, intervalSeries,
      Finset.sum_range_succ, map_ofNat]
    ring

theorem hostSeries_of_constant {H : Word} (h : ConstantProfile H) :
    hostSeries H = intervalSeries (H.sum+1) := by
  ext i
  simp only [coeff_hostSeries, h i, coeff_intervalSeries, Nat.lt_succ_iff]

theorem constant_filtered (k : ℕ) {H : Word} (h : ConstantProfile H) (hh : H.sum = k+1) :
    fallSeries H = vectorSeries ([2,0] ++ List.replicate k 1 ++ [-1,1]) := by
  rw [fallSeries, hostSeries_of_constant h, hh, show k+1+1 = 2+k by omega,
    intervalSeries_add 2 k, vectorSeries_repeat]
  norm_num [fallKernel, intervalSeries, Finset.sum_range_succ, map_ofNat]
  ring

theorem zero_large_filtered (k : ℕ) :
    fallSeries (gapHost [0,k+2]) = vectorSeries ([2,0,3,1] ++ List.replicate k 2 ++ [0,0,1]) := by
  rw [fallSeries, one_two_series, vectorSeries_repeat,
    show 0+(k+2)+2 = 4+k by omega, show k+2+1 = 3+k by omega,
    intervalSeries_add 4 k, intervalSeries_add 3 k]
  norm_num [fallKernel, intervalSeries, Finset.sum_range_succ, map_ofNat]
  ring

theorem zero_triple_filtered :
    fallSeries (gapHost [0,0,0]) = vectorSeries [2,0,3,1,0,0,1] := by
  rw [fallSeries, hostSeries_gapFormula]
  norm_num [fallKernel, gapFormula, intervalSeries, Finset.sum_range_succ, map_ofNat]
  ring

theorem zero_zero_one_one_filtered :
    fallSeries (gapHost [0,0,1,1]) = vectorSeries [2,0,3,3,6,9,7,0,1,3,1] := by
  rw [fallSeries, hostSeries_gapFormula]
  norm_num [fallKernel, gapFormula, intervalSeries, Finset.sum_range_succ, map_ofNat]
  ring

theorem zero_four_ones_filtered :
    fallSeries (gapHost [0,1,1,1,1]) = vectorSeries [2,0,3,3,6,9,15,24,39,31,6,5,11,6,1] := by
  rw [fallSeries, hostSeries_gapFormula]
  norm_num [fallKernel, gapFormula, intervalSeries, Finset.sum_range_succ, map_ofNat]
  ring

theorem five_ones_filtered :
    fallSeries (gapHost [1,1,1,1,1]) = vectorSeries [2,0,3,3,6,9,15,24,39,63,38,5,11,16,7,1] := by
  rw [fallSeries, hostSeries_gapFormula]
  norm_num [fallKernel, gapFormula, intervalSeries, Finset.sum_range_succ, map_ofNat]
  ring

end Vatter
