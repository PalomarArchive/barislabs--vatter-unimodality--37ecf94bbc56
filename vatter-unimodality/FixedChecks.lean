module

public import FixedFormulas

/-! Exact Lean certificates generated from the manuscript verification formulas. -/

@[expose] public section


namespace VatterSigns

set_option maxHeartbeats 0
set_option maxRecDepth 4096

private def terms_pole_3 : List Term := [
  (0, 0, 1), (1, 0, 2), (4, 0, -97/60), (5, 0, -59/30), (6, 0, 41/60)]

theorem pole_3 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ poleSign 3 x := by
  have heq : evaluate terms_pole_3 x 0 =
      poleSign 3 x := by
    norm_num [evaluate, terms_pole_3,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_pole_4 : List Term := [
  (0, 0, 1), (1, 0, 2), (2, 0, 3), (4, 0, 2/3), (5, 0, -19/15), (6, 0, -97/60), (7, 0, -59/30),
  (8, 0, 41/60)]

theorem pole_4 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ poleSign 4 x := by
  have heq : evaluate terms_pole_4 x 0 =
      poleSign 4 x := by
    norm_num [evaluate, terms_pole_4,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 8) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_upper_smoothed : List Term := [
  (0, 0, 1/10), (1, 0, -1/25), (2, 0, -381/2200), (3, 0, 15157/99000), (4, 0, -494/12375)]

theorem upper_smoothed (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ upperSmoothed x := by
  have heq : evaluate terms_upper_smoothed x 0 =
      upperSmoothed x := by
    norm_num [evaluate, terms_upper_smoothed,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_upper_cost_2 : List Term := [
  (0, 0, 1/2), (1, 0, -2/3), (2, 0, 27/40), (3, 0, -19/120)]

theorem upper_cost_2 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ upperCost 2 1 1 0 x := by
  have heq : evaluate terms_upper_cost_2 x 0 =
      upperCost 2 1 1 0 x := by
    norm_num [evaluate, terms_upper_cost_2,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_upper_cost_6 : List Term := [
  (0, 0, 3/2), (1, 0, -1/2), (2, 0, -37/120), (3, 0, 31/60), (4, 0, -19/120)]

theorem upper_cost_6 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ upperCost 6 3 2 1 x := by
  have heq : evaluate terms_upper_cost_6 x 0 =
      upperCost 6 3 2 1 x := by
    norm_num [evaluate, terms_upper_cost_6,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_upper_cost_3 : List Term := [
  (1, 0, 1/6), (2, 0, 31/60), (3, 0, -19/120)]

theorem upper_cost_3 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ upperCost 3 2 1 0 x := by
  have heq : evaluate terms_upper_cost_3 x 0 =
      upperCost 3 2 1 0 x := by
    norm_num [evaluate, terms_upper_cost_3,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_upper_cost_5 : List Term := [
  (0, 0, 1/2), (1, 0, 1), (2, 0, 43/120), (3, 0, -19/120)]

theorem upper_cost_5 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ upperCost 5 3 1 0 x := by
  have heq : evaluate terms_upper_cost_5 x 0 =
      upperCost 5 3 1 0 x := by
    norm_num [evaluate, terms_upper_cost_5,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_upper_cost_7 : List Term := [
  (0, 0, 1), (1, 0, 1/3), (2, 0, -7/15), (3, 0, 31/60), (4, 0, -19/120)]

theorem upper_cost_7 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ upperCost 7 4 2 1 x := by
  have heq : evaluate terms_upper_cost_7 x 0 =
      upperCost 7 4 2 1 x := by
    norm_num [evaluate, terms_upper_cost_7,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_upper_cost_9 : List Term := [
  (0, 0, 3/2), (1, 0, 7/6), (2, 0, -5/8), (3, 0, 31/60), (4, 0, -19/120)]

theorem upper_cost_9 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ upperCost 9 5 2 1 x := by
  have heq : evaluate terms_upper_cost_9 x 0 =
      upperCost 9 5 2 1 x := by
    norm_num [evaluate, terms_upper_cost_9,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_0 : List Term := [
  (0, 0, 1/2), (1, 0, -7/18), (2, 0, 67/180), (3, 0, -19/810)]

theorem payment_three_0 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign true 0 x := by
  have heq : evaluate terms_payment_three_0 x 0 =
      paymentSign true 0 x := by
    norm_num [evaluate, terms_payment_three_0,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_1 : List Term := [
  (1, 0, 7/18), (2, 0, -67/180), (3, 0, 19/810)]

theorem payment_three_1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign true 1 x := by
  have heq : evaluate terms_payment_three_1 x 0 =
      paymentSign true 1 x := by
    norm_num [evaluate, terms_payment_three_1,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_2 : List Term := [
  (1, 0, 7/9), (2, 0, -383/810), (3, 0, 247/1215), (4, 0, -361/36450)]

theorem payment_three_2 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign true 2 x := by
  have heq : evaluate terms_payment_three_2 x 0 =
      paymentSign true 2 x := by
    norm_num [evaluate, terms_payment_three_2,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_3 : List Term := [
  (1, 0, 1/3), (2, 0, 2/27), (3, 0, 1057/2430), (4, 0, -4961/24300), (5, 0, 1406/18225),
  (6, 0, -722/164025)]

theorem payment_three_3 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign true 3 x := by
  have heq : evaluate terms_payment_three_3 x 0 =
      paymentSign true 3 x := by
    norm_num [evaluate, terms_payment_three_3,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_4 : List Term := [
  (1, 0, 7/9), (2, 0, 937/810), (3, 0, -83/135), (4, 0, 3173/12150), (5, 0, -722/54675)]

theorem payment_three_4 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign true 4 x := by
  have heq : evaluate terms_payment_three_4 x 0 =
      paymentSign true 4 x := by
    norm_num [evaluate, terms_payment_three_4,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_5 : List Term := [
  (1, 0, 7/18), (2, 0, 31/324), (3, 0, 38/243), (4, 0, -361/36450)]

theorem payment_three_5 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign true 5 x := by
  have heq : evaluate terms_payment_three_5 x 0 =
      paymentSign true 5 x := by
    norm_num [evaluate, terms_payment_three_5,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_6 : List Term := [
  (0, 0, 1), (1, 0, -2/9), (2, 0, -5/27), (3, 0, 38/135)]

theorem payment_three_6 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign true 6 x := by
  have heq : evaluate terms_payment_three_6 x 0 =
      paymentSign true 6 x := by
    norm_num [evaluate, terms_payment_three_6,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_7 : List Term := [
  (1, 0, 10/9), (2, 0, 179/270), (3, 0, 1019/2430), (4, 0, -14069/72900), (5, 0, 5966/54675),
  (6, 0, -361/54675)]

theorem payment_three_7 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign true 7 x := by
  have heq : evaluate terms_payment_three_7 x 0 =
      paymentSign true 7 x := by
    norm_num [evaluate, terms_payment_three_7,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_8 : List Term := [
  (1, 0, 16/9), (2, 0, 53/90), (3, 0, 1043/2430), (4, 0, 15751/72900), (5, 0, -361/21870)]

theorem payment_three_8 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign true 8 x := by
  have heq : evaluate terms_payment_three_8 x 0 =
      paymentSign true 8 x := by
    norm_num [evaluate, terms_payment_three_8,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_2_3_1_0 : List Term := [
  (0, 0, 1/2), (1, 0, -5/18), (2, 0, 1117/1620), (3, 0, 31/162), (4, 0, -2576/18225),
  (5, 0, 323/4374), (6, 0, -722/164025)]

theorem payment_three_2_3_1_0 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall true 2 3 1 0 x := by
  have heq : evaluate terms_payment_three_2_3_1_0 x 0 =
      paymentFall true 2 3 1 0 x := by
    norm_num [evaluate, terms_payment_three_2_3_1_0,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_3_3_1_0 : List Term := [
  (0, 0, 1/2), (1, 0, 1/18), (2, 0, 457/1620), (3, 0, 731/1215), (4, 0, -5536/18225),
  (5, 0, 703/6075), (6, 0, -361/54675)]

theorem payment_three_3_3_1_0 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall true 3 3 1 0 x := by
  have heq : evaluate terms_payment_three_3_3_1_0 x 0 =
      paymentFall true 3 3 1 0 x := by
    norm_num [evaluate, terms_payment_three_3_3_1_0,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_5_4_1_0 : List Term := [
  (0, 0, 1), (1, 0, 1/9), (2, 0, 67/810), (3, 0, 1432/1215), (4, 0, -8249/14580),
  (5, 0, 21451/109350), (6, 0, -361/32805)]

theorem payment_three_5_4_1_0 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall true 5 4 1 0 x := by
  have heq : evaluate terms_payment_three_5_4_1_0 x 0 =
      paymentFall true 5 4 1 0 x := by
    norm_num [evaluate, terms_payment_three_5_4_1_0,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_5_8_5_1 : List Term := [
  (0, 0, 1/2), (1, 0, 5/6), (2, 0, 2191/1620), (3, 0, 742/1215), (4, 0, -24373/72900),
  (5, 0, 247/1350), (6, 0, -361/32805)]

theorem payment_three_5_8_5_1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall true 5 8 5 1 x := by
  have heq : evaluate terms_payment_three_5_8_5_1 x 0 =
      paymentFall true 5 8 5 1 x := by
    norm_num [evaluate, terms_payment_three_5_8_5_1,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_13_13_6_1 : List Term := [
  (0, 0, 2), (1, 0, 4/3), (2, 0, 671/810), (3, 0, 2249/810), (4, 0, -96559/72900),
  (5, 0, 9139/18225), (6, 0, -4693/164025)]

theorem payment_three_13_13_6_1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall true 13 13 6 1 x := by
  have heq : evaluate terms_payment_three_13_13_6_1 x 0 =
      paymentFall true 13 13 6 1 x := by
    norm_num [evaluate, terms_payment_three_13_13_6_1,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_three_21_18_7_1 : List Term := [
  (0, 0, 7/2), (1, 0, 11/6), (2, 0, 493/1620), (3, 0, 1201/243), (4, 0, -33749/14580),
  (5, 0, 29887/36450), (6, 0, -2527/54675)]

theorem payment_three_21_18_7_1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall true 21 18 7 1 x := by
  have heq : evaluate terms_payment_three_21_18_7_1 x 0 =
      paymentFall true 21 18 7 1 x := by
    norm_num [evaluate, terms_payment_three_21_18_7_1,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_0 : List Term := [
  (0, 0, 1/2), (1, 0, -2/3), (2, 0, 27/40), (3, 0, -19/120)]

theorem payment_larger_0 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign false 0 x := by
  have heq : evaluate terms_payment_larger_0 x 0 =
      paymentSign false 0 x := by
    norm_num [evaluate, terms_payment_larger_0,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_1 : List Term := [
  (1, 0, 2/3), (2, 0, -27/40), (3, 0, 19/120)]

theorem payment_larger_1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign false 1 x := by
  have heq : evaluate terms_payment_larger_1 x 0 =
      paymentSign false 1 x := by
    norm_num [evaluate, terms_payment_larger_1,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_2 : List Term := [
  (1, 0, 1), (2, 0, -10/9), (3, 0, 133/180), (4, 0, -361/3600)]

theorem payment_larger_2 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign false 2 x := by
  have heq : evaluate terms_payment_larger_2 x 0 =
      paymentSign false 2 x := by
    norm_num [evaluate, terms_payment_larger_2,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_3 : List Term := [
  (1, 0, 1/3), (2, 0, -19/120), (3, 0, 463/360), (4, 0, -2521/2400), (5, 0, 323/600),
  (6, 0, -361/3600)]

theorem payment_larger_3 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign false 3 x := by
  have heq : evaluate terms_payment_larger_3 x 0 =
      paymentSign false 3 x := by
    norm_num [evaluate, terms_payment_larger_3,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_4 : List Term := [
  (1, 0, 1), (2, 0, 20/9), (3, 0, -127/60), (4, 0, 551/400), (5, 0, -361/1800)]

theorem payment_larger_4 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign false 4 x := by
  have heq : evaluate terms_payment_larger_4 x 0 =
      paymentSign false 4 x := by
    norm_num [evaluate, terms_payment_larger_4,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_5 : List Term := [
  (1, 0, 1/2), (2, 0, 29/360), (3, 0, 19/45), (4, 0, -361/3600)]

theorem payment_larger_5 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign false 5 x := by
  have heq : evaluate terms_payment_larger_5 x 0 =
      paymentSign false 5 x := by
    norm_num [evaluate, terms_payment_larger_5,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_6 : List Term := [
  (0, 0, 1), (1, 0, -1/3), (2, 0, -5/12), (3, 0, 19/20)]

theorem payment_larger_6 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign false 6 x := by
  have heq : evaluate terms_payment_larger_6 x 0 =
      paymentSign false 6 x := by
    norm_num [evaluate, terms_payment_larger_6,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_7 : List Term := [
  (1, 0, 4/3), (2, 0, 121/120), (3, 0, 437/360), (4, 0, -7649/7200), (5, 0, 1273/1800),
  (6, 0, -361/2400)]

theorem payment_larger_7 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign false 7 x := by
  have heq : evaluate terms_payment_larger_7 x 0 =
      paymentSign false 7 x := by
    norm_num [evaluate, terms_payment_larger_7,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_8 : List Term := [
  (1, 0, 7/3), (2, 0, 27/40), (3, 0, 34/45), (4, 0, 4351/7200), (5, 0, -361/1440)]

theorem payment_larger_8 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentSign false 8 x := by
  have heq : evaluate terms_payment_larger_8 x 0 =
      paymentSign false 8 x := by
    norm_num [evaluate, terms_payment_larger_8,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_2_3_1_0 : List Term := [
  (0, 0, 1/2), (1, 0, -2/3), (2, 0, 403/360), (3, 0, 7/15), (4, 0, -329/450), (5, 0, 703/1440),
  (6, 0, -361/3600)]

theorem payment_larger_2_3_1_0 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall false 2 3 1 0 x := by
  have heq : evaluate terms_payment_larger_2_3_1_0 x 0 =
      paymentFall false 2 3 1 0 x := by
    norm_num [evaluate, terms_payment_larger_2_3_1_0,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_3_3_1_0 : List Term := [
  (0, 0, 1/2), (1, 0, -1/6), (2, 0, 43/360), (3, 0, 157/90), (4, 0, -2791/1800),
  (5, 0, 323/400), (6, 0, -361/2400)]

theorem payment_larger_3_3_1_0 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall false 3 3 1 0 x := by
  have heq : evaluate terms_payment_larger_3_3_1_0 x 0 =
      paymentFall false 3 3 1 0 x := by
    norm_num [evaluate, terms_payment_larger_3_3_1_0,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_5_4_1_0 : List Term := [
  (0, 0, 1), (1, 0, -1/6), (2, 0, -217/360), (3, 0, 1253/360), (4, 0, -4133/1440),
  (5, 0, 10051/7200), (6, 0, -361/1440)]

theorem payment_larger_5_4_1_0 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall false 5 4 1 0 x := by
  have heq : evaluate terms_payment_larger_5_4_1_0 x 0 =
      paymentFall false 5 4 1 0 x := by
    norm_num [evaluate, terms_payment_larger_5_4_1_0,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_5_8_5_1 : List Term := [
  (0, 0, 1/2), (1, 0, 2/3), (2, 0, 383/180), (3, 0, 121/72), (4, 0, -12913/7200),
  (5, 0, 2869/2400), (6, 0, -361/1440)]

theorem payment_larger_5_8_5_1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall false 5 8 5 1 x := by
  have heq : evaluate terms_payment_larger_5_8_5_1 x 0 =
      paymentFall false 5 8 5 1 x := by
    norm_num [evaluate, terms_payment_larger_5_8_5_1,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_13_13_6_1 : List Term := [
  (0, 0, 2), (1, 0, 1), (2, 0, -71/360), (3, 0, 327/40), (4, 0, -48979/7200),
  (5, 0, 4199/1200), (6, 0, -4693/7200)]

theorem payment_larger_13_13_6_1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall false 13 13 6 1 x := by
  have heq : evaluate terms_payment_larger_13_13_6_1 x 0 =
      paymentFall false 13 13 6 1 x := by
    norm_num [evaluate, terms_payment_larger_13_13_6_1,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)


private def terms_payment_larger_21_18_7_1 : List Term := [
  (0, 0, 7/2), (1, 0, 4/3), (2, 0, -227/90), (3, 0, 5281/360), (4, 0, -17009/1440),
  (5, 0, 13927/2400), (6, 0, -2527/2400)]

theorem payment_larger_21_18_7_1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ paymentFall false 21 18 7 1 x := by
  have heq : evaluate terms_payment_larger_21_18_7_1 x 0 =
      paymentFall false 21 18 7 1 x := by
    norm_num [evaluate, terms_payment_larger_21_18_7_1,
      poleSign, upperSmoothed, upperCost, paymentSign, paymentFall, paymentPole,
      paymentNeighbour, paymentDeficit, path, bracket, prefixSum]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 0) (by decide +kernel)
    hx₀ hx₁ (by norm_num) (by norm_num)

#print axioms pole_3
#print axioms pole_4
#print axioms upper_smoothed
#print axioms upper_cost_2
#print axioms upper_cost_6
#print axioms upper_cost_3
#print axioms upper_cost_5
#print axioms upper_cost_7
#print axioms upper_cost_9
#print axioms payment_three_0
#print axioms payment_three_1
#print axioms payment_three_2
#print axioms payment_three_3
#print axioms payment_three_4
#print axioms payment_three_5
#print axioms payment_three_6
#print axioms payment_three_7
#print axioms payment_three_8
#print axioms payment_three_2_3_1_0
#print axioms payment_three_3_3_1_0
#print axioms payment_three_5_4_1_0
#print axioms payment_three_5_8_5_1
#print axioms payment_three_13_13_6_1
#print axioms payment_three_21_18_7_1
#print axioms payment_larger_0
#print axioms payment_larger_1
#print axioms payment_larger_2
#print axioms payment_larger_3
#print axioms payment_larger_4
#print axioms payment_larger_5
#print axioms payment_larger_6
#print axioms payment_larger_7
#print axioms payment_larger_8
#print axioms payment_larger_2_3_1_0
#print axioms payment_larger_3_3_1_0
#print axioms payment_larger_5_4_1_0
#print axioms payment_larger_5_8_5_1
#print axioms payment_larger_13_13_6_1
#print axioms payment_larger_21_18_7_1

end VatterSigns
