module

public import SignsBernstein

/-! Shared parameter and coefficient formulas for the manuscript's gain signs. -/

@[expose] public section


namespace VatterSigns

noncomputable section

/-- The parameter subdivisions in the gain comparison. -/
inductive GainRange where
  | lower
  | middle
  | upper

/-- The finite gain inequalities in Section 7. -/
inductive GainSign where
  | coefficient (s : ℕ)
  | increment (s : ℕ)
  | first
  | nextCoefficient
  | gapAtLeastThree
  | gapTwo
  | gapTwoLarge
  | gapOneLarge

structure GainParameters where
  z : ℝ
  b : ℝ
  c : ℝ

def path (b : ℝ) : ℝ :=
  b * (1 / 3 + 19 / 60 * b)

def parameters (three : Bool) (region : GainRange) (x y : ℝ) : GainParameters :=
  match three, region with
  | true, .lower => ⟨2 / 3 * x, 2 / 3 * x * y, path (2 / 3 * x)⟩
  | true, .middle => ⟨2 / 3 + 1 / 3 * x, 2 / 3 * y, path (2 / 3 + 1 / 3 * x)⟩
  | true, .upper => ⟨1, 2 / 3 * y, 13 / 20 + 13 / 100 * x⟩
  | false, .upper => ⟨1, y, 13 / 20 + 7 / 40 * x⟩
  | false, _ => ⟨x, x * y, path x⟩

def initialSequence (lambda : ℝ) : ℕ → ℝ
  | 0 => -1
  | s + 1 => 1 + lambda * initialSequence lambda s

/-- The sum of the first n values, with an explicit recursion for concrete ranks. -/
def prefixSum (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => prefixSum f n + f n

def testRate (three solo : Bool) (p : GainParameters) : ℝ :=
  if solo then 1 + p.c
  else 1 + path p.b + (if three then 1 / 4 else 1 / 2) * (p.c - path p.b)

def gainCoefficient (three solo : Bool) (p : GainParameters) (s : ℕ) : ℝ :=
  let t := 1 + path p.b
  let lambda := 1 + p.c
  let e := p.z - p.b
  let R := testRate three solo p
  let theta : ℝ := if solo then 2 else 0
  1 + (lambda - R - e) * initialSequence lambda (s - 1) +
    e * (R - p.b) * prefixSum
      (fun i => p.b ^ i * initialSequence lambda (s - (i + 2))) (min s 3 - 1) +
    theta * ((lambda - t - e) * lambda ^ (s - 1) +
      e * (t - p.b) * prefixSum
        (fun i => p.b ^ i * lambda ^ (s - (i + 2))) (min s 4 - 1))

def accumulated (three solo : Bool) (p : GainParameters) : ℕ → ℝ
  | 0 => (if solo then 2 else 0) - 1
  | s + 1 => p.z * accumulated three solo p s + gainCoefficient three solo p (s + 1)

def bracket (z : ℝ) (M : ℕ) : ℝ :=
  prefixSum (fun i => z ^ i) M

/-- Real polynomial corresponding to one row of the manuscript's gain tests. -/
def gainPolynomial (three solo : Bool) (region : GainRange) (sign : GainSign)
    (x y : ℝ) : ℝ :=
  let p := parameters three region x y
  let C := gainCoefficient three solo p
  let E := accumulated three solo p
  let e := p.z - p.b
  let R := testRate three solo p
  let M := if three then 3 else 4
  let S := bracket p.z M
  match sign with
  | .coefficient s => C s
  | .increment s => E s - E (s - 1)
  | .first => E 1
  | .nextCoefficient => C 5 - C 4
  | .gapAtLeastThree => C (M + 1) - 1 + e * (R - p.b) * (1 / 2 + 3 / 4 * p.b)
  | .gapTwo => (C (M + 1) - 1) * (S - p.z ^ M + p.z * S) +
      e * (R - p.b) * (S + p.b * (S + p.z ^ (M - 1)))
  | .gapTwoLarge => C 6 - 1 + e * (R - p.b) * (1 + p.b) / 2
  | .gapOneLarge => (C 7 - 1) * bracket p.z 6 +
      C 6 * ((p.z - p.c) * bracket p.z 6 - p.z ^ 6)

end

end VatterSigns
