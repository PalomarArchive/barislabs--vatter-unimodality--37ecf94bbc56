module

public import SignFormulas

/-! The pole changes, upper gains and neighbouring inequalities outside the gain block. -/

@[expose] public section


namespace VatterSigns

noncomputable section

def poleSign (M : ℕ) (b : ℝ) : ℝ :=
  (bracket b M - b ^ M) ^ 2 -
    (1 + path b - b) * b ^ (M - 1) *
      prefixSum (fun i => (↑(M - i) : ℝ) * b ^ i) M

def upperSmoothed (b : ℝ) : ℝ :=
  let R := 3 / 2 + path b / 2
  let proportion := 40 / 33 * b ^ 2 + 3 / 5 * (1 - b ^ 2) + 9 / 25 * (b - b ^ 2)
  1 - (R - b) * proportion

def upperCost (cost p₀ p₁ p₂ : ℕ) (b : ℝ) : ℝ :=
  let R := 3 / 2 + path b / 2
  (cost : ℝ) - (R - b) * ((p₀ : ℝ) + (p₁ : ℝ) * b + (p₂ : ℝ) * b ^ 2)

def paymentPole (three : Bool) (x : ℝ) : ℝ :=
  if three then 2 / 3 * x else x

def paymentDeficit (three : Bool) (b : ℝ) : ℝ :=
  1 / 2 + path b * (if three then 1 / 4 else 1 / 2) - b

def paymentNeighbour (three : Bool) (b : ℝ) : ℝ :=
  2 - (1 + paymentDeficit three b) * (1 + b)

def paymentSign (three : Bool) (test : ℕ) (x : ℝ) : ℝ :=
  let b := paymentPole three x
  let t := 1 + path b
  let delta := t - b
  let D := paymentDeficit three b
  let L := paymentNeighbour three b
  match test with
  | 0 => L
  | 1 => 1 / 2 - L
  | 2 => 2 * delta * (1 - D) - 1
  | 3 => L * (2 * delta * (1 + b) - 1) - D * t
  | 4 => 2 * delta * (1 + b - (1 + 2 * b) * D) - 1
  | 5 => 1 / 2 - D * (2 * t - 1)
  | 6 => delta * (5 + 3 * b) - 4
  | 7 => L * (delta * (5 + 3 * b) - 4) + t - D * (4 * t - 1)
  | _ => L * (5 * t - 4) + t - D * (4 * t - 1)

def paymentFall (three : Bool) (A B C E : ℕ) (x : ℝ) : ℝ :=
  let b := paymentPole three x
  let t := 1 + path b
  let delta := t - b
  let D := paymentDeficit three b
  let L := paymentNeighbour three b
  L * (delta * ((B : ℝ) + b * A) - C) + t * E - D * (t * C - E)

end

end VatterSigns
