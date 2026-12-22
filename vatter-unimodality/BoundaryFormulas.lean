module

public import SignFormulas

/-! Initial gain comparisons for the concrete profile rows in the manuscript. -/

@[expose] public section


namespace VatterSigns

noncomputable section

def rankAt (h : List ℕ) (i : ℕ) : ℕ :=
  h[i]?.getD 0

def boundaryTop (M : ℕ) : ℚ :=
  if M = 3 then 2 / 3 else 1

def prefixRate (M : ℕ) (h : List ℕ) : ℚ :=
  ((h.take (M + 2)).sum : ℚ) / (h.take (M + 1)).sum

def windowRate (h : List ℕ) (j d : ℕ) : ℚ :=
  (((h.drop (j - d + 1)).take d).sum : ℚ) / ((h.drop (j - d)).take d).sum

def largestWindow (M : ℕ) (h : List ℕ) : ℚ :=
  (List.range M).foldl (fun current i => max current (windowRate h (M + 1) (i + 1))) 0

def boundaryLower (M : ℕ) (h : List ℕ) : ℚ :=
  max 0 ((20 : ℚ) / 13 * ((rankAt h (M + 1) : ℚ) / rankAt h M - 1))

def profileGain (M : ℕ) (h : List ℕ) (i : ℕ) : ℝ :=
  ((((h.drop (i - M)).take (min i M)).sum : ℕ) : ℝ) - rankAt h i

def boundaryGain (M : ℕ) (h : List ℕ) (b R : ℝ) : ℝ :=
  profileGain M h (M + 1) - (R - b) *
    prefixSum (fun i => profileGain M h (i + 1) * b ^ (M - (i + 1))) M

def pairedBoundary (M : ℕ) (h : List ℕ) (x : ℝ) : ℝ :=
  let b := (boundaryTop M : ℝ) * x
  let t := 1 + path b
  let eta : ℝ := if M = 3 then 3 / 4 else 1 / 2
  boundaryGain M h b (t + eta * ((prefixRate M h : ℝ) - t))

def singleBoundary (M : ℕ) (h : List ℕ) (x : ℝ) : ℝ :=
  let lo := boundaryLower M h
  let b := (lo : ℝ) + x * ((boundaryTop M : ℝ) - (lo : ℝ))
  boundaryGain M h b (largestWindow M h : ℝ)

end

end VatterSigns
