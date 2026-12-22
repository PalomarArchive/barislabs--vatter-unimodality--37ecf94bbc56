module

public import SignFormulas

/-! Exact Lean certificates generated from the manuscript verification formulas. -/

@[expose] public section


namespace VatterSigns

set_option maxHeartbeats 0
set_option maxRecDepth 4096

private def terms_three_solo_lower_c_1 : List Term := [
  (0, 0, 1), (1, 0, -2/9), (1, 1, 2/9), (2, 0, 38/135), (2, 2, -38/135)]

/-- The manuscript sign for ('C', 1) in the lower domain. -/
theorem three_solo_lower_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .lower (.coefficient 1) x y := by
  have heq : evaluate terms_three_solo_lower_c_1 x y =
      gainPolynomial true true .lower (.coefficient 1) x y := by
    norm_num [evaluate, terms_three_solo_lower_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_lower_e_difference_1 : List Term := [
  (1, 0, 4/9), (1, 1, 2/9), (2, 0, 38/135), (2, 2, -38/135)]

/-- The manuscript sign for ('E difference', 1) in the lower domain. -/
theorem three_solo_lower_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .lower (.increment 1) x y := by
  have heq : evaluate terms_three_solo_lower_e_difference_1 x y =
      gainPolynomial true true .lower (.increment 1) x y := by
    norm_num [evaluate, terms_three_solo_lower_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_lower_first : List Term := [
  (0, 0, 1), (1, 0, 4/9), (1, 1, 2/9), (2, 0, 38/135), (2, 2, -38/135)]

/-- The manuscript sign for E1 in the lower domain. -/
theorem three_solo_lower_first (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .lower .first x y := by
  have heq : evaluate terms_three_solo_lower_first x y =
      gainPolynomial true true .lower .first x y := by
    norm_num [evaluate, terms_three_solo_lower_first, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_lower_c_2 : List Term := [
  (0, 0, 1), (1, 0, -2/9), (1, 1, 2/9), (2, 0, 34/405), (2, 1, 4/81), (2, 2, -2/15),
  (3, 0, -76/1215), (3, 1, 152/1215), (3, 2, 152/1215), (3, 3, -76/405), (4, 0, 722/18225),
  (4, 2, -722/18225)]

/-- The manuscript sign for ('C', 2) in the lower domain. -/
theorem three_solo_lower_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .lower (.coefficient 2) x y := by
  have heq : evaluate terms_three_solo_lower_c_2 x y =
      gainPolynomial true true .lower (.coefficient 2) x y := by
    norm_num [evaluate, terms_three_solo_lower_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_lower_e_difference_2 : List Term := [
  (2, 0, 8/81), (2, 1, 16/81), (2, 2, 4/27), (3, 0, 152/1215), (3, 1, 152/1215),
  (3, 2, -76/1215), (3, 3, -76/405), (4, 0, 722/18225), (4, 2, -722/18225)]

/-- The manuscript sign for ('E difference', 2) in the lower domain. -/
theorem three_solo_lower_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .lower (.increment 2) x y := by
  have heq : evaluate terms_three_solo_lower_e_difference_2 x y =
      gainPolynomial true true .lower (.increment 2) x y := by
    norm_num [evaluate, terms_three_solo_lower_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_lower_c_3 : List Term := [
  (0, 0, 1), (1, 0, -2/9), (1, 1, 2/9), (2, 0, 74/405), (2, 1, -4/81), (2, 2, -2/15),
  (3, 0, 68/3645), (3, 1, -92/3645), (3, 2, 116/1215), (3, 3, -4/45), (4, 0, 76/2025),
  (4, 1, -304/10935), (4, 2, 1748/54675), (4, 3, 304/3645), (4, 4, -152/1215),
  (5, 1, 2888/164025), (5, 2, 1444/164025), (5, 3, -1444/54675), (6, 0, 13718/2460375),
  (6, 2, -13718/2460375)]

/-- The manuscript sign for ('C', 3) in the lower domain. -/
theorem three_solo_lower_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .lower (.coefficient 3) x y := by
  have heq : evaluate terms_three_solo_lower_c_3 x y =
      gainPolynomial true true .lower (.coefficient 3) x y := by
    norm_num [evaluate, terms_three_solo_lower_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_lower_e_difference_3 : List Term := [
  (2, 0, 8/81), (2, 1, -8/81), (3, 0, 536/3645), (3, 1, -68/3645), (3, 2, 28/405),
  (3, 3, 8/81), (4, 0, 494/6075), (4, 1, 608/10935), (4, 2, 1634/54675), (4, 3, -152/3645),
  (4, 4, -152/1215), (5, 0, 1444/54675), (5, 1, 2888/164025), (5, 2, -2888/164025),
  (5, 3, -1444/54675), (6, 0, 13718/2460375), (6, 2, -13718/2460375)]

/-- The manuscript sign for ('E difference', 3) in the lower domain. -/
theorem three_solo_lower_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .lower (.increment 3) x y := by
  have heq : evaluate terms_three_solo_lower_e_difference_3 x y =
      gainPolynomial true true .lower (.increment 3) x y := by
    norm_num [evaluate, terms_three_solo_lower_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_lower_gap_at_least_three : List Term := [
  (1, 0, 1/9), (1, 1, -1/9), (2, 0, 16/45), (2, 1, -1/9), (2, 2, -11/45), (3, 0, 41/243),
  (3, 1, 11/405), (3, 2, -8/243), (3, 3, -22/135), (4, 0, 11054/164025), (4, 1, 2267/32805),
  (4, 2, -4103/54675), (4, 3, -728/3645), (4, 4, 56/405), (5, 0, 5396/492075),
  (5, 1, 1292/164025), (5, 2, 2888/98415), (5, 3, -3344/164025), (5, 4, 608/10935),
  (5, 5, -304/3645), (6, 0, 26714/2460375), (6, 2, 722/820125), (6, 3, 2888/492075),
  (6, 4, -2888/164025), (7, 0, 27436/22143375), (7, 1, 54872/22143375), (7, 3, -27436/7381125),
  (8, 0, 260642/332150625), (8, 2, -260642/332150625)]

/-- The manuscript sign for g >= 3 in the lower domain. -/
theorem three_solo_lower_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .lower .gapAtLeastThree x y := by
  have heq : evaluate terms_three_solo_lower_gap_at_least_three x y =
      gainPolynomial true true .lower .gapAtLeastThree x y := by
    norm_num [evaluate, terms_three_solo_lower_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 8) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_lower_gap_two : List Term := [
  (1, 0, 4/9), (1, 1, -4/9), (2, 0, 26/45), (2, 1, -4/9), (2, 2, -2/15), (3, 0, 958/1215),
  (3, 1, -158/405), (3, 2, -376/1215), (3, 3, -4/45), (4, 0, 99794/164025), (4, 1, 2888/32805),
  (4, 2, -17438/54675), (4, 3, -376/729), (4, 4, 56/405), (5, 0, 123412/492075),
  (5, 1, 61636/492075), (5, 2, -82136/492075), (5, 3, -59984/164025), (5, 4, 2624/10935),
  (5, 5, -304/3645), (6, 0, 210074/2460375), (6, 1, 126704/1476225), (6, 2, -299662/7381125),
  (6, 3, -1208/6075), (6, 4, 29432/164025), (6, 5, -1216/10935), (7, 0, 187948/7381125),
  (7, 1, 209912/22143375), (7, 2, 603592/22143375), (7, 3, -103436/7381125),
  (7, 4, 4256/164025), (7, 5, -2432/32805), (8, 0, 4015042/332150625), (8, 1, 219488/66430125),
  (8, 2, -722/332150625), (8, 3, 5776/22143375), (8, 4, -23104/1476225),
  (9, 0, 713336/332150625), (9, 1, 438976/199290375), (9, 2, -1042568/996451875),
  (9, 3, -219488/66430125), (10, 0, 2085136/2989355625), (10, 2, -2085136/2989355625)]

/-- The manuscript sign for g = 2 in the lower domain. -/
theorem three_solo_lower_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .lower .gapTwo x y := by
  have heq : evaluate terms_three_solo_lower_gap_two x y =
      gainPolynomial true true .lower .gapTwo x y := by
    norm_num [evaluate, terms_three_solo_lower_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 10) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_middle_c_1 : List Term := [
  (0, 0, 143/135), (0, 1, 2/9), (0, 2, -38/135), (1, 0, 23/135), (2, 0, 19/270)]

/-- The manuscript sign for ('C', 1) in the middle domain. -/
theorem three_solo_middle_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .middle (.coefficient 1) x y := by
  have heq : evaluate terms_three_solo_middle_c_1 x y =
      gainPolynomial true true .middle (.coefficient 1) x y := by
    norm_num [evaluate, terms_three_solo_middle_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_middle_e_difference_1 : List Term := [
  (0, 0, 98/135), (0, 1, 2/9), (0, 2, -38/135), (1, 0, 68/135), (2, 0, 19/270)]

/-- The manuscript sign for ('E difference', 1) in the middle domain. -/
theorem three_solo_middle_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .middle (.increment 1) x y := by
  have heq : evaluate terms_three_solo_middle_e_difference_1 x y =
      gainPolynomial true true .middle (.increment 1) x y := by
    norm_num [evaluate, terms_three_solo_middle_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_middle_first : List Term := [
  (0, 0, 233/135), (0, 1, 2/9), (0, 2, -38/135), (1, 0, 68/135), (2, 0, 19/270)]

/-- The manuscript sign for E1 in the middle domain. -/
theorem three_solo_middle_first (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .middle .first x y := by
  have heq : evaluate terms_three_solo_middle_first x y =
      gainPolynomial true true .middle .first x y := by
    norm_num [evaluate, terms_three_solo_middle_first, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_middle_c_2 : List Term := [
  (0, 0, 15287/18225), (0, 1, 482/1215), (0, 2, -872/18225), (0, 3, -76/405),
  (1, 0, -761/18225), (1, 1, 182/1215), (1, 2, 418/18225), (2, 0, 407/12150), (2, 1, 38/1215),
  (2, 2, -361/36450), (3, 0, 437/36450), (4, 0, 361/145800)]

/-- The manuscript sign for ('C', 2) in the middle domain. -/
theorem three_solo_middle_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .middle (.coefficient 2) x y := by
  have heq : evaluate terms_three_solo_middle_c_2 x y =
      gainPolynomial true true .middle (.coefficient 2) x y := by
    norm_num [evaluate, terms_three_solo_middle_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_middle_e_difference_2 : List Term := [
  (0, 0, 4802/18225), (0, 1, 392/1215), (0, 2, 838/18225), (0, 3, -76/405), (1, 0, 6664/18225),
  (1, 1, 272/1215), (1, 2, -1292/18225), (2, 0, 1081/6075), (2, 1, 38/1215),
  (2, 2, -361/36450), (3, 0, 646/18225), (4, 0, 361/145800)]

/-- The manuscript sign for ('E difference', 2) in the middle domain. -/
theorem three_solo_middle_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .middle (.increment 2) x y := by
  have heq : evaluate terms_three_solo_middle_e_difference_2 x y =
      gainPolynomial true true .middle (.increment 2) x y := by
    norm_num [evaluate, terms_three_solo_middle_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_middle_c_3 : List Term := [
  (0, 0, 2515133/2460375), (0, 1, 22538/164025), (0, 2, -6548/2460375), (0, 3, -1744/54675),
  (0, 4, -152/1215), (1, 0, 156953/820125), (1, 1, -9254/164025), (1, 2, 201164/2460375),
  (1, 3, 836/54675), (2, 0, 22451/164025), (2, 1, -41/54675), (2, 2, 5111/820125),
  (2, 3, -361/54675), (3, 0, 34481/984150), (3, 1, 874/164025), (3, 2, -8303/4920750),
  (4, 0, 9937/1312200), (4, 1, 361/328050), (4, 2, -6859/19683000), (5, 0, 6859/6561000),
  (6, 0, 6859/78732000)]

/-- The manuscript sign for ('C', 3) in the middle domain. -/
theorem three_solo_middle_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .middle (.coefficient 3) x y := by
  have heq : evaluate terms_three_solo_middle_c_3 x y =
      gainPolynomial true true .middle (.coefficient 3) x y := by
    norm_num [evaluate, terms_three_solo_middle_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_middle_e_difference_3 : List Term := [
  (0, 0, 883568/2460375), (0, 1, -7252/164025), (0, 2, 186592/2460375), (0, 3, 1676/54675),
  (0, 4, -152/1215), (1, 0, 463148/820125), (1, 1, 8296/164025), (1, 2, 66164/2460375),
  (1, 3, -2584/54675), (2, 0, 112813/328050), (2, 1, 3469/54675), (2, 2, -23123/1640250),
  (2, 3, -361/54675), (3, 0, 52156/492075), (3, 1, 2584/164025), (3, 2, -12274/2460375),
  (4, 0, 12179/656100), (4, 1, 361/328050), (4, 2, -6859/19683000), (5, 0, 6137/3280500),
  (6, 0, 6859/78732000)]

/-- The manuscript sign for ('E difference', 3) in the middle domain. -/
theorem three_solo_middle_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .middle (.increment 3) x y := by
  have heq : evaluate terms_three_solo_middle_e_difference_3 x y =
      gainPolynomial true true .middle (.increment 3) x y := by
    norm_num [evaluate, terms_three_solo_middle_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_middle_gap_at_least_three : List Term := [
  (0, 0, 241350722/332150625), (0, 1, -2559808/22143375), (0, 2, -107274332/332150625),
  (0, 3, -2811646/7381125), (0, 4, 28912/164025), (0, 5, -304/3645),
  (1, 0, 287790203/332150625), (1, 1, 726677/7381125), (1, 2, -5323277/110716875),
  (1, 3, -877472/7381125), (1, 4, 1672/164025), (2, 0, 526988891/1328602500),
  (2, 1, 23539/295245), (2, 2, 144007/88573500), (2, 3, -15428/2460375), (2, 4, -722/164025),
  (3, 0, 283129927/2657205000), (3, 1, 665069/35429400), (3, 2, 28519/13286025),
  (3, 3, -8303/7381125), (4, 0, 6367027/265720500), (4, 1, 665/236196),
  (4, 2, -60287/88573500), (4, 3, -6859/29524500), (5, 0, 12129733/2657205000),
  (5, 1, 6859/14762250), (5, 2, -130321/885735000), (6, 0, 6892573/10628820000),
  (6, 1, 6859/177147000), (6, 2, -130321/10628820000), (7, 0, 624169/10628820000),
  (8, 0, 130321/42515280000)]

/-- The manuscript sign for g >= 3 in the middle domain. -/
theorem three_solo_middle_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .middle .gapAtLeastThree x y := by
  have heq : evaluate terms_three_solo_middle_gap_at_least_three x y =
      gainPolynomial true true .middle .gapAtLeastThree x y := by
    norm_num [evaluate, terms_three_solo_middle_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 8) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_middle_gap_two : List Term := [
  (0, 0, 8357297938/2989355625), (0, 1, -192295982/199290375), (0, 2, -2821178128/2989355625),
  (0, 3, -78803984/66430125), (0, 4, 838448/1476225), (0, 5, -8816/32805),
  (1, 0, 2530969549/597871125), (1, 1, 6698212/199290375), (1, 2, -2222758372/2989355625),
  (1, 3, -21238744/22143375), (1, 4, 453256/1476225), (1, 5, -4256/32805),
  (2, 0, 629109127/221433750), (2, 1, 175084511/398580750), (2, 2, -621960943/2989355625),
  (2, 3, -224156/820125), (2, 4, 20098/492075), (2, 5, -608/32805),
  (3, 0, 4618556909/3985807500), (3, 1, 46732297/199290375), (3, 2, -49493332/2989355625),
  (3, 3, -2643707/66430125), (3, 4, -6764/1476225), (4, 0, 659851031/1992903750),
  (4, 1, 9630023/159432300), (4, 2, 1526743/2391484500), (4, 3, -344717/88573500),
  (4, 4, -1444/1476225), (5, 0, 67015033/885735000), (5, 1, 2089084/199290375),
  (5, 2, -25250867/23914845000), (5, 3, -361/590490), (6, 0, 18513491/1275458400),
  (6, 1, 2348723/1594323000), (6, 2, -40142117/95659380000), (6, 3, -6859/132860250),
  (7, 0, 70544929/31886460000), (7, 1, 130321/797161500), (7, 2, -2476099/47829690000),
  (8, 0, 3476791/14171760000), (8, 1, 6859/797161500), (8, 2, -130321/47829690000),
  (9, 0, 3408923/191318760000), (10, 0, 130321/191318760000)]

/-- The manuscript sign for g = 2 in the middle domain. -/
theorem three_solo_middle_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .middle .gapTwo x y := by
  have heq : evaluate terms_three_solo_middle_gap_two x y =
      gainPolynomial true true .middle .gapTwo x y := by
    norm_num [evaluate, terms_three_solo_middle_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 10) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_upper_c_1 : List Term := [
  (0, 0, 13/10), (0, 1, 2/9), (0, 2, -38/135), (1, 0, 13/50)]

/-- The manuscript sign for ('C', 1) in the upper domain. -/
theorem three_solo_upper_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .upper (.coefficient 1) x y := by
  have heq : evaluate terms_three_solo_upper_c_1 x y =
      gainPolynomial true true .upper (.coefficient 1) x y := by
    norm_num [evaluate, terms_three_solo_upper_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_upper_e_difference_1 : List Term := [
  (0, 0, 13/10), (0, 1, 2/9), (0, 2, -38/135), (1, 0, 13/50)]

/-- The manuscript sign for ('E difference', 1) in the upper domain. -/
theorem three_solo_upper_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .upper (.increment 1) x y := by
  have heq : evaluate terms_three_solo_upper_e_difference_1 x y =
      gainPolynomial true true .upper (.increment 1) x y := by
    norm_num [evaluate, terms_three_solo_upper_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_upper_first : List Term := [
  (0, 0, 23/10), (0, 1, 2/9), (0, 2, -38/135), (1, 0, 13/50)]

/-- The manuscript sign for E1 in the upper domain. -/
theorem three_solo_upper_first (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .upper .first x y := by
  have heq : evaluate terms_three_solo_upper_first x y =
      gainPolynomial true true .upper .first x y := by
    norm_num [evaluate, terms_three_solo_upper_first, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_upper_c_2 : List Term := [
  (0, 0, 169/200), (0, 1, 26/45), (0, 2, -47/1350), (0, 3, -76/405), (1, 0, 169/500),
  (1, 1, 26/225), (1, 2, -247/6750), (2, 0, 169/5000)]

/-- The manuscript sign for ('C', 2) in the upper domain. -/
theorem three_solo_upper_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .upper (.coefficient 2) x y := by
  have heq : evaluate terms_three_solo_upper_c_2 x y =
      gainPolynomial true true .upper (.coefficient 2) x y := by
    norm_num [evaluate, terms_three_solo_upper_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_upper_e_difference_2 : List Term := [
  (0, 0, 169/200), (0, 1, 26/45), (0, 2, -47/1350), (0, 3, -76/405), (1, 0, 169/500),
  (1, 1, 26/225), (1, 2, -247/6750), (2, 0, 169/5000)]

/-- The manuscript sign for ('E difference', 2) in the upper domain. -/
theorem three_solo_upper_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .upper (.increment 2) x y := by
  have heq : evaluate terms_three_solo_upper_e_difference_2 x y =
      gainPolynomial true true .upper (.increment 2) x y := by
    norm_num [evaluate, terms_three_solo_upper_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_upper_c_3 : List Term := [
  (0, 0, 5577/4000), (0, 1, 13/150), (0, 2, 2249/27000), (0, 3, -47/2025), (0, 4, -152/1215),
  (1, 0, 13351/20000), (1, 1, 104/1125), (1, 2, -481/67500), (1, 3, -247/10125),
  (2, 0, 9971/100000), (2, 1, 169/11250), (2, 2, -3211/675000), (3, 0, 2197/500000)]

/-- The manuscript sign for ('C', 3) in the upper domain. -/
theorem three_solo_upper_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .upper (.coefficient 3) x y := by
  have heq : evaluate terms_three_solo_upper_c_3 x y =
      gainPolynomial true true .upper (.coefficient 3) x y := by
    norm_num [evaluate, terms_three_solo_upper_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_upper_e_difference_3 : List Term := [
  (0, 0, 5577/4000), (0, 1, 13/150), (0, 2, 2249/27000), (0, 3, -47/2025), (0, 4, -152/1215),
  (1, 0, 13351/20000), (1, 1, 104/1125), (1, 2, -481/67500), (1, 3, -247/10125),
  (2, 0, 9971/100000), (2, 1, 169/11250), (2, 2, -3211/675000), (3, 0, 2197/500000)]

/-- The manuscript sign for ('E difference', 3) in the upper domain. -/
theorem three_solo_upper_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .upper (.increment 3) x y := by
  have heq : evaluate terms_three_solo_upper_e_difference_3 x y =
      gainPolynomial true true .upper (.increment 3) x y := by
    norm_num [evaluate, terms_three_solo_upper_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_upper_gap_at_least_three : List Term := [
  (0, 0, 170041/80000), (0, 1, 127/1500), (0, 2, -22087/60000), (0, 3, -20551/40500),
  (0, 4, 1106/6075), (0, 5, -304/3645), (1, 0, 134771/100000), (1, 1, 1391/7500),
  (1, 2, -275509/2700000), (1, 3, -4381/101250), (1, 4, -494/30375), (2, 0, 251303/1000000),
  (2, 1, 8281/225000), (2, 2, -118469/13500000), (2, 3, -3211/1012500), (3, 0, 50531/2500000),
  (3, 1, 2197/1125000), (3, 2, -41743/67500000), (4, 0, 28561/50000000)]

/-- The manuscript sign for g >= 3 in the upper domain. -/
theorem three_solo_upper_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .upper .gapAtLeastThree x y := by
  have heq : evaluate terms_three_solo_upper_gap_at_least_three x y =
      gainPolynomial true true .upper .gapAtLeastThree x y := by
    norm_num [evaluate, terms_three_solo_upper_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_solo_upper_gap_two : List Term := [
  (0, 0, 183241/16000), (0, 1, -37/200), (0, 2, -68861/36000), (0, 3, -19951/8100),
  (0, 4, 1106/1215), (0, 5, -304/729), (1, 0, 136071/20000), (1, 1, 2717/3000),
  (1, 2, -283309/540000), (1, 3, -4381/20250), (1, 4, -494/6075), (2, 0, 251303/200000),
  (2, 1, 8281/45000), (2, 2, -118469/2700000), (2, 3, -3211/202500), (3, 0, 50531/500000),
  (3, 1, 2197/225000), (3, 2, -41743/13500000), (4, 0, 28561/10000000)]

/-- The manuscript sign for g = 2 in the upper domain. -/
theorem three_solo_upper_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true true .upper .gapTwo x y := by
  have heq : evaluate terms_three_solo_upper_gap_two x y =
      gainPolynomial true true .upper .gapTwo x y := by
    norm_num [evaluate, terms_three_solo_upper_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_lower_c_1 : List Term := [
  (0, 0, 1), (1, 0, 1/2), (1, 1, -1/2), (2, 0, -19/180), (2, 2, 19/180)]

/-- The manuscript sign for ('C', 1) in the lower domain. -/
theorem three_paired_lower_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .lower (.coefficient 1) x y := by
  have heq : evaluate terms_three_paired_lower_c_1 x y =
      gainPolynomial true false .lower (.coefficient 1) x y := by
    norm_num [evaluate, terms_three_paired_lower_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_lower_e_difference_1 : List Term := [
  (0, 0, 2), (1, 0, -1/6), (1, 1, -1/2), (2, 0, -19/180), (2, 2, 19/180)]

/-- The manuscript sign for ('E difference', 1) in the lower domain. -/
theorem three_paired_lower_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .lower (.increment 1) x y := by
  have heq : evaluate terms_three_paired_lower_e_difference_1 x y =
      gainPolynomial true false .lower (.increment 1) x y := by
    norm_num [evaluate, terms_three_paired_lower_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_lower_first : List Term := [
  (0, 0, 1), (1, 0, -1/6), (1, 1, -1/2), (2, 0, -19/180), (2, 2, 19/180)]

/-- The manuscript sign for E1 in the lower domain. -/
theorem three_paired_lower_first (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .lower .first x y := by
  have heq : evaluate terms_three_paired_lower_first x y =
      gainPolynomial true false .lower .first x y := by
    norm_num [evaluate, terms_three_paired_lower_first, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_lower_c_2 : List Term := [
  (0, 0, 1), (1, 0, -2/3), (1, 1, 2/3), (2, 0, 2/27), (2, 1, 7/27), (2, 2, -1/3),
  (3, 0, 19/810), (3, 1, -19/405), (3, 2, -19/405), (3, 3, 19/270), (4, 0, -361/24300),
  (4, 2, 361/24300)]

/-- The manuscript sign for ('C', 2) in the lower domain. -/
theorem three_paired_lower_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .lower (.coefficient 2) x y := by
  have heq : evaluate terms_three_paired_lower_c_2 x y =
      gainPolynomial true false .lower (.coefficient 2) x y := by
    norm_num [evaluate, terms_three_paired_lower_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_lower_e_difference_2 : List Term := [
  (1, 0, 1/6), (1, 1, 7/6), (2, 0, 37/540), (2, 1, -2/27), (2, 2, -79/180), (3, 0, -19/405),
  (3, 1, -19/405), (3, 2, 19/810), (3, 3, 19/270), (4, 0, -361/24300), (4, 2, 361/24300)]

/-- The manuscript sign for ('E difference', 2) in the lower domain. -/
theorem three_paired_lower_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .lower (.increment 2) x y := by
  have heq : evaluate terms_three_paired_lower_e_difference_2 x y =
      gainPolynomial true false .lower (.increment 2) x y := by
    norm_num [evaluate, terms_three_paired_lower_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_lower_c_3 : List Term := [
  (0, 0, 1), (1, 0, -1/2), (1, 1, 1/2), (2, 0, 37/540), (2, 1, -11/27), (2, 2, 61/180),
  (3, 0, -37/1215), (3, 1, 137/2430), (3, 2, 53/270), (3, 3, -2/9), (4, 0, 19/24300),
  (4, 1, 38/3645), (4, 2, -1957/72900), (4, 3, -38/1215), (4, 4, 19/405), (5, 1, -361/54675),
  (5, 2, -361/109350), (5, 3, 361/36450), (6, 0, -6859/3280500), (6, 2, 6859/3280500)]

/-- The manuscript sign for ('C', 3) in the lower domain. -/
theorem three_paired_lower_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .lower (.coefficient 3) x y := by
  have heq : evaluate terms_three_paired_lower_c_3 x y =
      gainPolynomial true false .lower (.coefficient 3) x y := by
    norm_num [evaluate, terms_three_paired_lower_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_lower_e_difference_3 : List Term := [
  (1, 0, 1/6), (1, 1, -1/6), (2, 0, 19/180), (2, 1, 1/9), (2, 2, 121/180), (3, 0, -2/243),
  (3, 1, 131/2430), (3, 2, -4/81), (3, 3, -79/270), (4, 0, -19/1215), (4, 1, -76/3645),
  (4, 2, -19/729), (4, 3, 19/1215), (4, 4, 19/405), (5, 0, -361/36450), (5, 1, -361/54675),
  (5, 2, 361/54675), (5, 3, 361/36450), (6, 0, -6859/3280500), (6, 2, 6859/3280500)]

/-- The manuscript sign for ('E difference', 3) in the lower domain. -/
theorem three_paired_lower_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .lower (.increment 3) x y := by
  have heq : evaluate terms_three_paired_lower_e_difference_3 x y =
      gainPolynomial true false .lower (.increment 3) x y := by
    norm_num [evaluate, terms_three_paired_lower_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_lower_gap_at_least_three : List Term := [
  (2, 0, 16/135), (2, 1, -2/27), (2, 2, -2/45), (3, 0, -49/972), (3, 1, 43/972),
  (3, 2, -89/1620), (3, 3, 11/180), (4, 0, 8/2187), (4, 1, -307/43740), (4, 2, 541/14580),
  (4, 3, 7/4860), (4, 4, -19/540), (5, 0, -1349/328050), (5, 1, 133/36450),
  (5, 2, 6023/328050), (5, 3, -3097/109350), (5, 4, 38/3645), (6, 0, -361/182250),
  (6, 2, -3971/1640250), (6, 3, -361/164025), (6, 4, 361/54675), (7, 0, -6859/14762250),
  (7, 1, -6859/7381125), (7, 3, 6859/4920750), (8, 0, -130321/442867500),
  (8, 2, 130321/442867500)]

/-- The manuscript sign for g >= 3 in the lower domain. -/
theorem three_paired_lower_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .lower .gapAtLeastThree x y := by
  have heq : evaluate terms_three_paired_lower_gap_at_least_three x y =
      gainPolynomial true false .lower .gapAtLeastThree x y := by
    norm_num [evaluate, terms_three_paired_lower_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 8) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_lower_gap_two : List Term := [
  (1, 0, 1/3), (1, 1, -1/3), (2, 0, 37/270), (2, 1, -4/27), (2, 2, 1/90), (3, 0, 29/243),
  (3, 1, -253/1215), (3, 2, 1/135), (3, 3, 11/135), (4, 0, 457/10935), (4, 1, 881/10935),
  (4, 2, -70/729), (4, 3, 5/243), (4, 4, -19/405), (5, 0, -14449/328050), (5, 1, 11117/328050),
  (5, 2, -10057/328050), (5, 3, 6743/109350), (5, 4, -76/3645), (6, 0, -2303/546750),
  (6, 1, 1034/492075), (6, 2, 253747/4920750), (6, 3, -103/3645), (6, 4, -1159/54675),
  (7, 0, -33269/4920750), (7, 1, 17081/7381125), (7, 2, 96634/7381125),
  (7, 3, -131461/4920750), (7, 4, 988/54675), (8, 0, -1184441/442867500),
  (8, 1, -27436/22143375), (8, 2, -822719/442867500), (8, 3, -722/7381125),
  (8, 4, 2888/492075), (9, 0, -89167/110716875), (9, 1, -54872/66430125),
  (9, 2, 130321/332150625), (9, 3, 27436/22143375), (10, 0, -260642/996451875),
  (10, 2, 260642/996451875)]

/-- The manuscript sign for g = 2 in the lower domain. -/
theorem three_paired_lower_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .lower .gapTwo x y := by
  have heq : evaluate terms_three_paired_lower_gap_two x y =
      gainPolynomial true false .lower .gapTwo x y := by
    norm_num [evaluate, terms_three_paired_lower_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 10) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_middle_c_1 : List Term := [
  (0, 0, 251/180), (0, 1, -1/2), (0, 2, 19/180), (1, 0, 13/90), (2, 0, -19/720)]

/-- The manuscript sign for ('C', 1) in the middle domain. -/
theorem three_paired_middle_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .middle (.coefficient 1) x y := by
  have heq : evaluate terms_three_paired_middle_c_1 x y =
      gainPolynomial true false .middle (.coefficient 1) x y := by
    norm_num [evaluate, terms_three_paired_middle_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_middle_e_difference_1 : List Term := [
  (0, 0, 311/180), (0, 1, -1/2), (0, 2, 19/180), (1, 0, -17/90), (2, 0, -19/720)]

/-- The manuscript sign for ('E difference', 1) in the middle domain. -/
theorem three_paired_middle_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .middle (.increment 1) x y := by
  have heq : evaluate terms_three_paired_middle_e_difference_1 x y =
      gainPolynomial true false .middle (.increment 1) x y := by
    norm_num [evaluate, terms_three_paired_middle_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_middle_first : List Term := [
  (0, 0, 131/180), (0, 1, -1/2), (0, 2, 19/180), (1, 0, -17/90), (2, 0, -19/720)]

/-- The manuscript sign for E1 in the middle domain. -/
theorem three_paired_middle_first (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .middle .first x y := by
  have heq : evaluate terms_three_paired_middle_first x y =
      gainPolynomial true false .middle .first x y := by
    norm_num [evaluate, terms_three_paired_middle_first, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_middle_c_2 : List Term := [
  (0, 0, 10109/24300), (0, 1, 356/405), (0, 2, -8879/24300), (0, 3, 19/270),
  (1, 0, -6167/24300), (1, 1, 67/810), (1, 2, -209/24300), (2, 0, 28/2025), (2, 1, -19/1620),
  (2, 2, 361/97200), (3, 0, -437/97200), (4, 0, -361/388800)]

/-- The manuscript sign for ('C', 2) in the middle domain. -/
theorem three_paired_middle_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .middle (.coefficient 2) x y := by
  have heq : evaluate terms_three_paired_middle_c_2 x y =
      gainPolynomial true false .middle (.coefficient 2) x y := by
    norm_num [evaluate, terms_three_paired_middle_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_middle_e_difference_2 : List Term := [
  (0, 0, 2107/12150), (0, 1, 847/810), (0, 2, -4867/12150), (0, 3, 19/270), (1, 0, 629/12150),
  (1, 1, -34/405), (1, 2, 323/12150), (2, 0, -1307/32400), (2, 1, -19/1620), (2, 2, 361/97200),
  (3, 0, -323/24300), (4, 0, -361/388800)]

/-- The manuscript sign for ('E difference', 2) in the middle domain. -/
theorem three_paired_middle_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .middle (.increment 2) x y := by
  have heq : evaluate terms_three_paired_middle_e_difference_2 x y =
      gainPolynomial true false .middle (.increment 2) x y := by
    norm_num [evaluate, terms_three_paired_middle_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_middle_c_3 : List Term := [
  (0, 0, 1760831/3280500), (0, 1, 8354/54675), (0, 2, 1663639/3280500), (0, 3, -8879/36450),
  (0, 4, 19/405), (1, 0, -253549/1093500), (1, 1, -7922/54675), (1, 2, 231383/3280500),
  (1, 3, -209/36450), (2, 0, -2707/218700), (2, 1, 1751/145800), (2, 2, -26467/4374000),
  (2, 3, 361/145800), (3, 0, -11341/1312200), (3, 1, -437/218700), (3, 2, 8303/13122000),
  (4, 0, -209/109350), (4, 1, -361/874800), (4, 2, 6859/52488000), (5, 0, -6859/17496000),
  (6, 0, -6859/209952000)]

/-- The manuscript sign for ('C', 3) in the middle domain. -/
theorem three_paired_middle_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .middle (.coefficient 3) x y := by
  have heq : evaluate terms_three_paired_middle_c_3 x y =
      gainPolynomial true false .middle (.coefficient 3) x y := by
    norm_num [evaluate, terms_three_paired_middle_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_middle_e_difference_3 : List Term := [
  (0, 0, 193844/820125), (0, 1, -1591/54675), (0, 2, 496561/820125), (0, 3, -4867/18225),
  (0, 4, 19/405), (1, 0, 31229/273375), (1, 1, 3553/54675), (1, 2, -30073/820125),
  (1, 3, 323/18225), (2, 0, -15677/437400), (2, 1, -1759/145800), (2, 2, 3439/2187000),
  (2, 3, 361/145800), (3, 0, -17357/656100), (3, 1, -323/54675), (3, 2, 6137/3280500),
  (4, 0, -21109/3499200), (4, 1, -361/874800), (4, 2, 6859/52488000), (5, 0, -6137/8748000),
  (6, 0, -6859/209952000)]

/-- The manuscript sign for ('E difference', 3) in the middle domain. -/
theorem three_paired_middle_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .middle (.increment 3) x y := by
  have heq : evaluate terms_three_paired_middle_e_difference_3 x y =
      gainPolynomial true false .middle (.increment 3) x y := by
    norm_num [evaluate, terms_three_paired_middle_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_middle_gap_at_least_three : List Term := [
  (0, 0, 7186976/110716875), (0, 1, -503903/14762250), (0, 2, -20391299/442867500),
  (0, 3, 82232/2460375), (0, 4, -3971/218700), (1, 0, 27627037/885735000),
  (1, 1, 23293/19683000), (1, 2, 9807257/295245000), (1, 3, -553393/19683000),
  (1, 4, 646/54675), (2, 0, -44108983/1771470000), (2, 1, 30643/3936600),
  (2, 2, 605797/29524500), (2, 3, -43567/6561000), (2, 4, 361/218700),
  (3, 0, -66101651/3542940000), (3, 1, -13001/9447840), (3, 2, 644879/354294000),
  (3, 3, 8303/19683000), (4, 0, -1848431/354294000), (4, 1, -10127/15746400),
  (4, 2, 58843/472392000), (4, 3, 6859/78732000), (5, 0, -4675919/3542940000),
  (5, 1, -6859/39366000), (5, 2, 130321/2361960000), (6, 0, -372913/1771470000),
  (6, 1, -6859/472392000), (6, 2, 130321/28343520000), (7, 0, -624169/28343520000),
  (8, 0, -130321/113374080000)]

/-- The manuscript sign for g >= 3 in the middle domain. -/
theorem three_paired_middle_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .middle .gapAtLeastThree x y := by
  have heq : evaluate terms_three_paired_middle_gap_at_least_three x y =
      gainPolynomial true false .middle .gapAtLeastThree x y := by
    norm_num [evaluate, terms_three_paired_middle_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 8) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_middle_gap_two : List Term := [
  (0, 0, 2282850091/3985807500), (0, 1, -76116487/132860250), (0, 2, -178186921/3985807500),
  (0, 3, 2433328/22143375), (0, 4, -31996/492075), (1, 0, 80564794/199290375),
  (1, 1, -11840863/132860250), (1, 2, -11147597/1992903750), (1, 3, -301049/14762250),
  (1, 4, 3553/492075), (2, 0, -380047/98415000), (2, 1, 4041889/66430125),
  (2, 2, 956697101/15943230000), (2, 3, -90649/2187000), (2, 4, 11191/656100),
  (3, 0, -480705997/5314410000), (3, 1, 12873713/531441000), (3, 2, 593400269/15943230000),
  (3, 3, -2464963/177147000), (3, 4, 5111/984150), (4, 0, -136492003/2657205000),
  (4, 1, -586697/425152800), (4, 2, 96618877/12754584000), (4, 3, -127243/236196000),
  (4, 4, 361/984150), (5, 0, -6501053/393660000), (5, 1, -467417/265720500),
  (5, 2, 49490117/63772920000), (5, 3, 361/1574640), (6, 0, -1033837/265720500),
  (6, 1, -1958843/4251528000), (6, 2, 32734397/255091680000), (6, 3, 6859/354294000),
  (7, 0, -58816039/85030560000), (7, 1, -130321/2125764000), (7, 2, 2476099/127545840000),
  (8, 0, -1067477/12597120000), (8, 1, -6859/2125764000), (8, 2, 130321/127545840000),
  (9, 0, -3408923/510183360000), (10, 0, -130321/510183360000)]

/-- The manuscript sign for g = 2 in the middle domain. -/
theorem three_paired_middle_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .middle .gapTwo x y := by
  have heq : evaluate terms_three_paired_middle_gap_two x y =
      gainPolynomial true false .middle .gapTwo x y := by
    norm_num [evaluate, terms_three_paired_middle_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 10) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_upper_c_1 : List Term := [
  (0, 0, 121/80), (0, 1, -1/2), (0, 2, 19/180), (1, 0, -39/400)]

/-- The manuscript sign for ('C', 1) in the upper domain. -/
theorem three_paired_upper_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .upper (.coefficient 1) x y := by
  have heq : evaluate terms_three_paired_upper_c_1 x y =
      gainPolynomial true false .upper (.coefficient 1) x y := by
    norm_num [evaluate, terms_three_paired_upper_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_upper_e_difference_1 : List Term := [
  (0, 0, 121/80), (0, 1, -1/2), (0, 2, 19/180), (1, 0, -39/400)]

/-- The manuscript sign for ('E difference', 1) in the upper domain. -/
theorem three_paired_upper_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .upper (.increment 1) x y := by
  have heq : evaluate terms_three_paired_upper_e_difference_1 x y =
      gainPolynomial true false .upper (.increment 1) x y := by
    norm_num [evaluate, terms_three_paired_upper_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_upper_c_2 : List Term := [
  (0, 0, 273/1600), (0, 1, 19/20), (0, 2, -1333/3600), (0, 3, 19/270), (1, 0, -117/4000),
  (1, 1, -13/300), (1, 2, 247/18000), (2, 0, -507/40000)]

/-- The manuscript sign for ('C', 2) in the upper domain. -/
theorem three_paired_upper_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .upper (.coefficient 2) x y := by
  have heq : evaluate terms_three_paired_upper_c_2 x y =
      gainPolynomial true false .upper (.coefficient 2) x y := by
    norm_num [evaluate, terms_three_paired_upper_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_upper_e_difference_2 : List Term := [
  (0, 0, 273/1600), (0, 1, 19/20), (0, 2, -1333/3600), (0, 3, 19/270), (1, 0, -117/4000),
  (1, 1, -13/300), (1, 2, 247/18000), (2, 0, -507/40000)]

/-- The manuscript sign for ('E difference', 2) in the upper domain. -/
theorem three_paired_upper_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .upper (.increment 2) x y := by
  have heq : evaluate terms_three_paired_upper_e_difference_2 x y =
      gainPolynomial true false .upper (.increment 2) x y := by
    norm_num [evaluate, terms_three_paired_upper_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_upper_c_3 : List Term := [
  (0, 0, 9009/32000), (0, 1, 7/400), (0, 2, 4579/8000), (0, 3, -1333/5400), (0, 4, 19/405),
  (1, 0, -4173/160000), (1, 1, 13/1500), (1, 2, -221/20000), (1, 3, 247/27000),
  (2, 0, -19773/800000), (2, 1, -169/30000), (2, 2, 3211/1800000), (3, 0, -6591/4000000)]

/-- The manuscript sign for ('C', 3) in the upper domain. -/
theorem three_paired_upper_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .upper (.coefficient 3) x y := by
  have heq : evaluate terms_three_paired_upper_c_3 x y =
      gainPolynomial true false .upper (.coefficient 3) x y := by
    norm_num [evaluate, terms_three_paired_upper_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_upper_e_difference_3 : List Term := [
  (0, 0, 9009/32000), (0, 1, 7/400), (0, 2, 4579/8000), (0, 3, -1333/5400), (0, 4, 19/405),
  (1, 0, -4173/160000), (1, 1, 13/1500), (1, 2, -221/20000), (1, 3, 247/27000),
  (2, 0, -19773/800000), (2, 1, -169/30000), (2, 2, 3211/1800000), (3, 0, -6591/4000000)]

/-- The manuscript sign for ('E difference', 3) in the upper domain. -/
theorem three_paired_upper_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .upper (.increment 3) x y := by
  have heq : evaluate terms_three_paired_upper_e_difference_3 x y =
      gainPolynomial true false .upper (.increment 3) x y := by
    norm_num [evaluate, terms_three_paired_upper_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_upper_gap_at_least_three : List Term := [
  (0, 0, 29297/640000), (0, 1, -219/8000), (0, 2, 13963/1440000), (0, 3, -89/108000),
  (0, 4, -19/4050), (1, 0, 1963/200000), (1, 1, 2639/120000), (1, 2, 222469/7200000),
  (1, 3, -4589/270000), (1, 4, 247/40500), (2, 0, -353379/8000000), (2, 1, -4901/600000),
  (2, 2, 18083/12000000), (2, 3, 3211/2700000), (3, 0, -59319/10000000), (3, 1, -2197/3000000),
  (3, 2, 41743/180000000), (4, 0, -85683/400000000)]

/-- The manuscript sign for g >= 3 in the upper domain. -/
theorem three_paired_upper_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .upper .gapAtLeastThree x y := by
  have heq : evaluate terms_three_paired_upper_gap_at_least_three x y =
      gainPolynomial true false .upper .gapAtLeastThree x y := by
    norm_num [evaluate, terms_three_paired_upper_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_three_paired_upper_gap_two : List Term := [
  (0, 0, 103697/128000), (0, 1, -929/1600), (0, 2, 5321/96000), (0, 3, 731/21600),
  (0, 4, -19/540), (1, 0, 2613/40000), (1, 1, 2509/24000), (1, 2, 24141/160000),
  (1, 3, -4589/54000), (1, 4, 247/8100), (2, 0, -353379/1600000), (2, 1, -4901/120000),
  (2, 2, 18083/2400000), (2, 3, 3211/540000), (3, 0, -59319/2000000), (3, 1, -2197/600000),
  (3, 2, 41743/36000000), (4, 0, -85683/80000000)]

/-- The manuscript sign for g = 2 in the upper domain. -/
theorem three_paired_upper_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial true false .upper .gapTwo x y := by
  have heq : evaluate terms_three_paired_upper_gap_two x y =
      gainPolynomial true false .upper .gapTwo x y := by
    norm_num [evaluate, terms_three_paired_upper_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_c_1 : List Term := [
  (0, 0, 1), (1, 0, -1/3), (1, 1, 1/3), (2, 0, 19/30), (2, 2, -19/30)]

/-- The manuscript sign for ('C', 1) in the lower domain. -/
theorem larger_solo_lower_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower (.coefficient 1) x y := by
  have heq : evaluate terms_larger_solo_lower_c_1 x y =
      gainPolynomial false true .lower (.coefficient 1) x y := by
    norm_num [evaluate, terms_larger_solo_lower_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_e_difference_1 : List Term := [
  (1, 0, 2/3), (1, 1, 1/3), (2, 0, 19/30), (2, 2, -19/30)]

/-- The manuscript sign for ('E difference', 1) in the lower domain. -/
theorem larger_solo_lower_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower (.increment 1) x y := by
  have heq : evaluate terms_larger_solo_lower_e_difference_1 x y =
      gainPolynomial false true .lower (.increment 1) x y := by
    norm_num [evaluate, terms_larger_solo_lower_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_first : List Term := [
  (0, 0, 1), (1, 0, 2/3), (1, 1, 1/3), (2, 0, 19/30), (2, 2, -19/30)]

/-- The manuscript sign for E1 in the lower domain. -/
theorem larger_solo_lower_first (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower .first x y := by
  have heq : evaluate terms_larger_solo_lower_first x y =
      gainPolynomial false true .lower .first x y := by
    norm_num [evaluate, terms_larger_solo_lower_first, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_c_2 : List Term := [
  (0, 0, 1), (1, 0, -1/3), (1, 1, 1/3), (2, 0, 17/90), (2, 1, 1/9), (2, 2, -3/10),
  (3, 0, -19/90), (3, 1, 19/45), (3, 2, 19/45), (3, 3, -19/30), (4, 0, 361/1800),
  (4, 2, -361/1800)]

/-- The manuscript sign for ('C', 2) in the lower domain. -/
theorem larger_solo_lower_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower (.coefficient 2) x y := by
  have heq : evaluate terms_larger_solo_lower_c_2 x y =
      gainPolynomial false true .lower (.coefficient 2) x y := by
    norm_num [evaluate, terms_larger_solo_lower_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_e_difference_2 : List Term := [
  (2, 0, 2/9), (2, 1, 4/9), (2, 2, 1/3), (3, 0, 19/45), (3, 1, 19/45), (3, 2, -19/90),
  (3, 3, -19/30), (4, 0, 361/1800), (4, 2, -361/1800)]

/-- The manuscript sign for ('E difference', 2) in the lower domain. -/
theorem larger_solo_lower_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower (.increment 2) x y := by
  have heq : evaluate terms_larger_solo_lower_e_difference_2 x y =
      gainPolynomial false true .lower (.increment 2) x y := by
    norm_num [evaluate, terms_larger_solo_lower_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_c_3 : List Term := [
  (0, 0, 1), (1, 0, -1/3), (1, 1, 1/3), (2, 0, 37/90), (2, 1, -1/9), (2, 2, -3/10),
  (3, 0, 17/270), (3, 1, -23/270), (3, 2, 29/90), (3, 3, -3/10), (4, 0, 19/100),
  (4, 1, -19/135), (4, 2, 437/2700), (4, 3, 19/45), (4, 4, -19/30), (5, 1, 361/2700),
  (5, 2, 361/5400), (5, 3, -361/1800), (6, 0, 6859/108000), (6, 2, -6859/108000)]

/-- The manuscript sign for ('C', 3) in the lower domain. -/
theorem larger_solo_lower_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower (.coefficient 3) x y := by
  have heq : evaluate terms_larger_solo_lower_c_3 x y =
      gainPolynomial false true .lower (.coefficient 3) x y := by
    norm_num [evaluate, terms_larger_solo_lower_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_e_difference_3 : List Term := [
  (2, 0, 2/9), (2, 1, -2/9), (3, 0, 67/135), (3, 1, -17/270), (3, 2, 7/30), (3, 3, 1/3),
  (4, 0, 247/600), (4, 1, 38/135), (4, 2, 817/5400), (4, 3, -19/90), (4, 4, -19/30),
  (5, 0, 361/1800), (5, 1, 361/2700), (5, 2, -361/2700), (5, 3, -361/1800),
  (6, 0, 6859/108000), (6, 2, -6859/108000)]

/-- The manuscript sign for ('E difference', 3) in the lower domain. -/
theorem larger_solo_lower_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower (.increment 3) x y := by
  have heq : evaluate terms_larger_solo_lower_e_difference_3 x y =
      gainPolynomial false true .lower (.increment 3) x y := by
    norm_num [evaluate, terms_larger_solo_lower_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_c_4 : List Term := [
  (0, 0, 1), (1, 0, -1/3), (1, 1, 1/3), (2, 0, 19/30), (2, 1, -1/3), (2, 2, -3/10),
  (3, 0, 37/90), (3, 2, 8/9), (3, 3, -13/10), (4, 0, 5527/16200), (4, 1, 91/810),
  (4, 2, -769/5400), (4, 3, -91/90), (4, 4, 7/10), (5, 0, 1349/16200), (5, 1, 323/5400),
  (5, 2, 361/1620), (5, 3, -209/1350), (5, 4, 19/45), (5, 5, -19/30), (6, 0, 13357/108000),
  (6, 2, 361/36000), (6, 3, 361/5400), (6, 4, -361/1800), (7, 0, 6859/324000),
  (7, 1, 6859/162000), (7, 3, -6859/108000), (8, 0, 130321/6480000), (8, 2, -130321/6480000)]

/-- The manuscript sign for ('C', 4) in the lower domain. -/
theorem larger_solo_lower_c_4 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower (.coefficient 4) x y := by
  have heq : evaluate terms_larger_solo_lower_c_4 x y =
      gainPolynomial false true .lower (.coefficient 4) x y := by
    norm_num [evaluate, terms_larger_solo_lower_c_4, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 8) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_e_difference_4 : List Term := [
  (2, 0, 2/9), (2, 1, -2/9), (3, 0, 77/135), (3, 1, -37/270), (3, 2, 17/30), (3, 3, -1),
  (4, 0, 10489/16200), (4, 1, 77/405), (4, 2, -383/5400), (4, 3, -11/10), (4, 4, 4/3),
  (5, 0, 4009/8100), (5, 1, 1121/5400), (5, 2, 2489/8100), (5, 3, -893/5400), (5, 4, -19/90),
  (5, 5, -19/30), (6, 0, 4693/18000), (6, 1, 361/2700), (6, 2, -361/6000), (6, 3, -361/2700),
  (6, 4, -361/1800), (7, 0, 6859/81000), (7, 1, 6859/162000), (7, 2, -6859/108000),
  (7, 3, -6859/108000), (8, 0, 130321/6480000), (8, 2, -130321/6480000)]

/-- The manuscript sign for ('E difference', 4) in the lower domain. -/
theorem larger_solo_lower_e_difference_4 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower (.increment 4) x y := by
  have heq : evaluate terms_larger_solo_lower_e_difference_4 x y =
      gainPolynomial false true .lower (.increment 4) x y := by
    norm_num [evaluate, terms_larger_solo_lower_e_difference_4, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 8) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_next_coefficient : List Term := [
  (2, 0, 2/9), (2, 1, -2/9), (3, 0, 19/45), (3, 1, 1/90), (3, 2, -43/30), (3, 3, 1),
  (4, 0, 1823/5400), (4, 1, 19/90), (4, 2, -623/5400), (4, 3, -13/30), (5, 0, 5927/24300),
  (5, 1, 91/2430), (5, 2, 3791/16200), (5, 3, -4043/5400), (5, 4, 7/30), (6, 0, 131993/972000),
  (6, 1, 1349/24300), (6, 2, 28367/972000), (6, 3, -6023/16200), (6, 4, 1957/5400),
  (6, 5, -19/90), (7, 0, 32851/486000), (7, 1, 6137/324000), (7, 2, 71839/972000),
  (7, 3, -361/13500), (7, 4, 361/5400), (7, 5, -361/1800), (8, 0, 898529/19440000),
  (8, 1, 6859/486000), (8, 2, 6859/2160000), (8, 4, -6859/108000), (9, 0, 130321/9720000),
  (9, 1, 130321/9720000), (9, 2, -130321/19440000), (9, 3, -130321/6480000),
  (10, 0, 2476099/388800000), (10, 2, -2476099/388800000)]

/-- The manuscript sign for C5-C4 in the lower domain. -/
theorem larger_solo_lower_next_coefficient (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower .nextCoefficient x y := by
  have heq : evaluate terms_larger_solo_lower_next_coefficient x y =
      gainPolynomial false true .lower .nextCoefficient x y := by
    norm_num [evaluate, terms_larger_solo_lower_next_coefficient, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 10) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_gap_at_least_three : List Term := [
  (1, 0, 1/6), (1, 1, -1/6), (2, 0, 46/45), (2, 1, -17/36), (2, 2, -11/20), (3, 0, 119/120),
  (3, 1, 37/360), (3, 2, -139/90), (3, 3, 9/20), (4, 0, 2749/4050), (4, 1, 727/1296),
  (4, 2, -1783/3600), (4, 3, -13/9), (4, 4, 7/10), (5, 0, 15901/48600), (5, 1, 4727/48600),
  (5, 2, 2467/5400), (5, 3, -4879/5400), (5, 4, 59/90), (5, 5, -19/30), (6, 0, 126103/486000),
  (6, 1, 1349/24300), (6, 2, 19057/486000), (6, 3, -247/810), (6, 4, 437/2700), (6, 5, -19/90),
  (7, 0, 86279/972000), (7, 1, 3971/64800), (7, 2, 71839/972000), (7, 3, -361/4000),
  (7, 4, 361/5400), (7, 5, -361/1800), (8, 0, 322373/4860000), (8, 1, 6859/486000),
  (8, 2, -6859/405000), (8, 4, -6859/108000), (9, 0, 130321/9720000), (9, 1, 130321/9720000),
  (9, 2, -130321/19440000), (9, 3, -130321/6480000), (10, 0, 2476099/388800000),
  (10, 2, -2476099/388800000)]

/-- The manuscript sign for g >= 3 in the lower domain. -/
theorem larger_solo_lower_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower .gapAtLeastThree x y := by
  have heq : evaluate terms_larger_solo_lower_gap_at_least_three x y =
      gainPolynomial false true .lower .gapAtLeastThree x y := by
    norm_num [evaluate, terms_larger_solo_lower_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 10) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_gap_two : List Term := [
  (1, 0, 2/3), (1, 1, -2/3), (2, 0, 137/90), (2, 1, -11/9), (2, 2, -3/10), (3, 0, 127/36),
  (3, 1, -7/4), (3, 2, -223/90), (3, 3, 7/10), (4, 0, 40823/8100), (4, 1, -89/81),
  (4, 2, -1079/300), (4, 3, -47/45), (4, 4, 7/10), (5, 0, 277627/48600), (5, 1, 31847/48600),
  (5, 2, -23747/5400), (5, 3, -18319/5400), (5, 4, 37/18), (5, 5, -19/30),
  (6, 0, 689261/162000), (6, 1, 9634/6075), (6, 2, -1766543/486000), (6, 3, -29167/8100),
  (6, 4, 7757/2700), (6, 5, -133/90), (7, 0, 2546251/972000), (7, 1, 3953/2400),
  (7, 2, -80533/972000), (7, 3, -1748321/324000), (7, 4, 1861/600), (7, 5, -3401/1800),
  (8, 0, 6887423/4860000), (8, 1, 53731/121500), (8, 2, 909637/810000), (8, 3, -420781/162000),
  (8, 4, 184141/108000), (8, 5, -209/100), (9, 0, 8189513/9720000), (9, 1, 891727/3240000),
  (9, 2, 721867/3888000), (9, 3, -5251961/6480000), (9, 4, 5947/18000), (9, 5, -247/300),
  (10, 0, 4944617/14400000), (10, 1, 287717/1620000), (10, 2, 4068109/43200000),
  (10, 3, -715141/3240000), (10, 4, 361/54000), (10, 5, -361/900), (11, 0, 11159593/64800000),
  (11, 1, 89167/1620000), (11, 2, -48013/800000), (11, 3, -130321/3240000),
  (11, 4, -6859/54000), (12, 0, 7688939/194400000), (12, 1, 130321/4860000),
  (12, 2, -1694173/64800000), (12, 3, -130321/3240000), (13, 0, 2476099/194400000),
  (13, 2, -2476099/194400000)]

/-- The manuscript sign for g = 2 in the lower domain. -/
theorem larger_solo_lower_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower .gapTwo x y := by
  have heq : evaluate terms_larger_solo_lower_gap_two x y =
      gainPolynomial false true .lower .gapTwo x y := by
    norm_num [evaluate, terms_larger_solo_lower_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 13) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_gap_two_large : List Term := [
  (1, 0, 1/6), (1, 1, -1/6), (2, 0, 56/45), (2, 1, -17/18), (2, 2, -3/10), (3, 0, 1607/1080),
  (3, 1, -47/1080), (3, 2, -119/45), (3, 3, 6/5), (4, 0, 3977/3240), (4, 1, 2029/3240),
  (4, 2, -109/108), (4, 3, -139/90), (4, 4, 7/10), (5, 0, 19861/24300), (5, 1, 5069/24300),
  (5, 2, 134/675), (5, 3, -37/25), (5, 4, 8/9), (5, 5, -19/30), (6, 0, 170141/291600),
  (6, 1, 5551/29160), (6, 2, 10679/97200), (6, 3, -5743/5400), (6, 4, 3251/5400),
  (6, 5, -19/45), (7, 0, 135527/486000), (7, 1, 80617/729000), (7, 2, 21109/91125),
  (7, 3, -232313/486000), (7, 4, 133/405), (7, 5, -1273/2700), (8, 0, 346199/1944000),
  (8, 1, 151981/2916000), (8, 2, 4693/233280), (8, 3, -123101/972000), (8, 4, 361/36000),
  (8, 5, -361/2700), (9, 0, 3710719/58320000), (9, 1, 2188021/58320000),
  (9, 2, 322373/29160000), (9, 3, -157757/3240000), (9, 5, -6859/108000),
  (10, 0, 2476099/77760000), (10, 1, 130321/14580000), (10, 2, -130321/9331200),
  (10, 3, -130321/19440000), (10, 4, -130321/6480000), (11, 0, 2476099/388800000),
  (11, 1, 2476099/583200000), (11, 2, -2476099/583200000), (11, 3, -2476099/388800000),
  (12, 0, 47045881/23328000000), (12, 2, -47045881/23328000000)]

/-- The manuscript sign for g = 2, M >= 5 in the lower domain. -/
theorem larger_solo_lower_gap_two_large (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower .gapTwoLarge x y := by
  have heq : evaluate terms_larger_solo_lower_gap_two_large x y =
      gainPolynomial false true .lower .gapTwoLarge x y := by
    norm_num [evaluate, terms_larger_solo_lower_gap_two_large, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 12) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_lower_gap_one_large : List Term := [
  (1, 0, 1/3), (1, 1, 1/3), (2, 0, 197/180), (2, 1, -4/9), (2, 2, -3/10), (3, 0, 1031/270),
  (3, 1, -679/540), (3, 2, -176/45), (3, 3, 17/10), (4, 0, 20657/3240), (4, 1, -85/162),
  (4, 2, -7621/1080), (4, 3, 77/90), (4, 4, 7/10), (5, 0, 51154/6075), (5, 1, 3689/24300),
  (5, 2, -3469/450), (5, 3, -488/225), (5, 4, 103/45), (5, 5, -19/30), (6, 0, 514453/58320),
  (6, 1, 80303/145800), (6, 2, -719329/97200), (6, 3, -25447/5400), (6, 4, 20411/5400),
  (6, 5, -76/45), (7, 0, 15576611/1458000), (7, 1, 44969/243000), (7, 2, -5146003/729000),
  (7, 3, -3039413/486000), (7, 4, 38153/8100), (7, 5, -6973/2700), (8, 0, 10460593/1166400),
  (8, 1, 6522077/2916000), (8, 2, -12066841/1944000), (8, 3, -6666553/972000),
  (8, 4, 1635769/324000), (8, 5, -2869/900), (9, 0, 121190113/19440000),
  (9, 1, 140745181/58320000), (9, 2, -25869617/29160000), (9, 3, -30565937/3240000),
  (9, 4, 819509/162000), (9, 5, -365579/108000), (10, 0, 903864529/233280000),
  (10, 1, 11735081/9720000), (10, 2, 263244023/233280000), (10, 3, -24884897/3888000),
  (10, 4, 23578039/6480000), (10, 5, -6897/2000), (11, 0, 2657236427/1166400000),
  (11, 1, 468481799/583200000), (11, 2, 1083169/1518750), (11, 3, -1342724219/388800000),
  (11, 4, 662651/360000), (11, 5, -13091/6000), (12, 0, 8705926787/7776000000),
  (12, 1, 124458949/291600000), (12, 2, 11365465999/23328000000), (12, 3, -28789351/21600000),
  (12, 4, 687553/1080000), (12, 5, -24073/18000), (13, 0, 6577117121/11664000000),
  (13, 1, 59965349/291600000), (13, 2, 255306059/11664000000), (13, 3, -73253759/194400000),
  (13, 4, -65341/3240000), (13, 5, -21299/54000), (14, 0, 2422729121/11664000000),
  (14, 1, 3285461/32400000), (14, 2, -213993941/11664000000), (14, 3, -2668151/21600000),
  (14, 4, -130321/3240000), (14, 5, -6859/54000), (15, 0, 938441521/11664000000),
  (15, 1, 7688939/291600000), (15, 2, -157297447/3888000000), (15, 3, -1694173/64800000),
  (15, 4, -130321/3240000), (16, 0, 195611821/11664000000), (16, 1, 2476099/291600000),
  (16, 2, -146089841/11664000000), (16, 3, -2476099/194400000), (17, 0, 47045881/11664000000),
  (17, 2, -47045881/11664000000)]

/-- The manuscript sign for g = 1, M >= 6 in the lower domain. -/
theorem larger_solo_lower_gap_one_large (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .lower .gapOneLarge x y := by
  have heq : evaluate terms_larger_solo_lower_gap_one_large x y =
      gainPolynomial false true .lower .gapOneLarge x y := by
    norm_num [evaluate, terms_larger_solo_lower_gap_one_large, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 17) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_c_1 : List Term := [
  (0, 0, 13/10), (0, 1, 1/3), (0, 2, -19/30), (1, 0, 7/20)]

/-- The manuscript sign for ('C', 1) in the upper domain. -/
theorem larger_solo_upper_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper (.coefficient 1) x y := by
  have heq : evaluate terms_larger_solo_upper_c_1 x y =
      gainPolynomial false true .upper (.coefficient 1) x y := by
    norm_num [evaluate, terms_larger_solo_upper_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_e_difference_1 : List Term := [
  (0, 0, 13/10), (0, 1, 1/3), (0, 2, -19/30), (1, 0, 7/20)]

/-- The manuscript sign for ('E difference', 1) in the upper domain. -/
theorem larger_solo_upper_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper (.increment 1) x y := by
  have heq : evaluate terms_larger_solo_upper_e_difference_1 x y =
      gainPolynomial false true .upper (.increment 1) x y := by
    norm_num [evaluate, terms_larger_solo_upper_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_first : List Term := [
  (0, 0, 23/10), (0, 1, 1/3), (0, 2, -19/30), (1, 0, 7/20)]

/-- The manuscript sign for E1 in the upper domain. -/
theorem larger_solo_upper_first (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper .first x y := by
  have heq : evaluate terms_larger_solo_upper_first x y =
      gainPolynomial false true .upper .first x y := by
    norm_num [evaluate, terms_larger_solo_upper_first, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_c_2 : List Term := [
  (0, 0, 169/200), (0, 1, 13/15), (0, 2, -47/600), (0, 3, -19/30), (1, 0, 91/200),
  (1, 1, 7/30), (1, 2, -133/1200), (2, 0, 49/800)]

/-- The manuscript sign for ('C', 2) in the upper domain. -/
theorem larger_solo_upper_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper (.coefficient 2) x y := by
  have heq : evaluate terms_larger_solo_upper_c_2 x y =
      gainPolynomial false true .upper (.coefficient 2) x y := by
    norm_num [evaluate, terms_larger_solo_upper_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_e_difference_2 : List Term := [
  (0, 0, 169/200), (0, 1, 13/15), (0, 2, -47/600), (0, 3, -19/30), (1, 0, 91/200),
  (1, 1, 7/30), (1, 2, -133/1200), (2, 0, 49/800)]

/-- The manuscript sign for ('E difference', 2) in the upper domain. -/
theorem larger_solo_upper_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper (.increment 2) x y := by
  have heq : evaluate terms_larger_solo_upper_e_difference_2 x y =
      gainPolynomial false true .upper (.increment 2) x y := by
    norm_num [evaluate, terms_larger_solo_upper_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_c_3 : List Term := [
  (0, 0, 5577/4000), (0, 1, 13/100), (0, 2, 2249/12000), (0, 3, -47/600), (0, 4, -19/30),
  (1, 0, 7189/8000), (1, 1, 14/75), (1, 2, -259/12000), (1, 3, -133/1200), (2, 0, 2891/16000),
  (2, 1, 49/1200), (2, 2, -931/48000), (3, 0, 343/32000)]

/-- The manuscript sign for ('C', 3) in the upper domain. -/
theorem larger_solo_upper_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper (.coefficient 3) x y := by
  have heq : evaluate terms_larger_solo_upper_c_3 x y =
      gainPolynomial false true .upper (.coefficient 3) x y := by
    norm_num [evaluate, terms_larger_solo_upper_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_e_difference_3 : List Term := [
  (0, 0, 5577/4000), (0, 1, 13/100), (0, 2, 2249/12000), (0, 3, -47/600), (0, 4, -19/30),
  (1, 0, 7189/8000), (1, 1, 14/75), (1, 2, -259/12000), (1, 3, -133/1200), (2, 0, 2891/16000),
  (2, 1, 49/1200), (2, 2, -931/48000), (3, 0, 343/32000)]

/-- The manuscript sign for ('E difference', 3) in the upper domain. -/
theorem larger_solo_upper_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper (.increment 3) x y := by
  have heq : evaluate terms_larger_solo_upper_e_difference_3 x y =
      gainPolynomial false true .upper (.increment 3) x y := by
    norm_num [evaluate, terms_larger_solo_upper_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_c_4 : List Term := [
  (0, 0, 184041/80000), (0, 1, 429/2000), (0, 2, 52739/80000), (0, 3, -29551/12000),
  (0, 4, 553/600), (0, 5, -19/30), (1, 0, 69069/40000), (1, 1, 1323/4000),
  (1, 2, -85351/480000), (1, 3, -2359/12000), (1, 4, -133/1200), (2, 0, 72863/160000),
  (2, 1, 2401/24000), (2, 2, -34349/960000), (2, 3, -931/48000), (3, 0, 7889/160000),
  (3, 1, 343/48000), (3, 2, -6517/1920000), (4, 0, 2401/1280000)]

/-- The manuscript sign for ('C', 4) in the upper domain. -/
theorem larger_solo_upper_c_4 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper (.coefficient 4) x y := by
  have heq : evaluate terms_larger_solo_upper_c_4 x y =
      gainPolynomial false true .upper (.coefficient 4) x y := by
    norm_num [evaluate, terms_larger_solo_upper_c_4, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_e_difference_4 : List Term := [
  (0, 0, 184041/80000), (0, 1, 429/2000), (0, 2, 52739/80000), (0, 3, -29551/12000),
  (0, 4, 553/600), (0, 5, -19/30), (1, 0, 69069/40000), (1, 1, 1323/4000),
  (1, 2, -85351/480000), (1, 3, -2359/12000), (1, 4, -133/1200), (2, 0, 72863/160000),
  (2, 1, 2401/24000), (2, 2, -34349/960000), (2, 3, -931/48000), (3, 0, 7889/160000),
  (3, 1, 343/48000), (3, 2, -6517/1920000), (4, 0, 2401/1280000)]

/-- The manuscript sign for ('E difference', 4) in the upper domain. -/
theorem larger_solo_upper_e_difference_4 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper (.increment 4) x y := by
  have heq : evaluate terms_larger_solo_upper_e_difference_4 x y =
      gainPolynomial false true .upper (.increment 4) x y := by
    norm_num [evaluate, terms_larger_solo_upper_e_difference_4, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_next_coefficient : List Term := [
  (0, 0, 2392533/1600000), (0, 1, 5577/40000), (0, 2, -1954393/1600000),
  (0, 3, -144163/240000), (0, 4, 7189/12000), (0, 5, -247/600), (1, 0, 39039/25600),
  (1, 1, 10101/40000), (1, 2, -420511/2400000), (1, 3, -89397/160000), (1, 4, 357/4000),
  (1, 5, -133/1200), (2, 0, 382837/640000), (2, 1, 14749/120000), (2, 2, -173999/3200000),
  (2, 3, -15043/320000), (2, 4, -931/48000), (3, 0, 143031/1280000), (3, 1, 10633/480000),
  (3, 2, -27097/3200000), (3, 3, -6517/1920000), (4, 0, 50421/5120000), (4, 1, 2401/1920000),
  (4, 2, -45619/76800000), (5, 0, 16807/51200000)]

/-- The manuscript sign for C5-C4 in the upper domain. -/
theorem larger_solo_upper_next_coefficient (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper .nextCoefficient x y := by
  have heq : evaluate terms_larger_solo_upper_next_coefficient x y =
      gainPolynomial false true .upper .nextCoefficient x y := by
    norm_num [evaluate, terms_larger_solo_upper_next_coefficient, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_gap_at_least_three : List Term := [
  (0, 0, 5793353/1600000), (0, 1, 10657/40000), (0, 2, -3279613/1600000),
  (0, 3, -185061/80000), (0, 4, 6083/4000), (0, 5, -209/200), (1, 0, 2137079/640000),
  (1, 1, 25081/40000), (1, 2, -193711/400000), (1, 3, -362551/480000), (1, 4, -259/12000),
  (1, 5, -133/1200), (2, 0, 674289/640000), (2, 1, 4459/20000), (2, 2, -865487/9600000),
  (2, 3, -63749/960000), (2, 4, -931/48000), (3, 0, 206143/1280000), (3, 1, 14063/480000),
  (3, 2, -28469/2400000), (3, 3, -6517/1920000), (4, 0, 2401/204800), (4, 1, 2401/1920000),
  (4, 2, -45619/76800000), (5, 0, 16807/51200000)]

/-- The manuscript sign for g >= 3 in the upper domain. -/
theorem larger_solo_upper_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper .gapAtLeastThree x y := by
  have heq : evaluate terms_larger_solo_upper_gap_at_least_three x y =
      gainPolynomial false true .upper .gapAtLeastThree x y := by
    norm_num [evaluate, terms_larger_solo_upper_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_gap_two : List Term := [
  (0, 0, 41873471/1600000), (0, 1, 5099/40000), (0, 2, -21097291/1600000),
  (0, 3, -1315427/80000), (0, 4, 42581/4000), (0, 5, -1463/200), (1, 0, 15015553/640000),
  (1, 1, 170317/40000), (1, 2, -1338477/400000), (1, 3, -2537857/480000), (1, 4, -1813/12000),
  (1, 5, -931/1200), (2, 0, 4720023/640000), (2, 1, 31213/20000), (2, 2, -6058409/9600000),
  (2, 3, -446243/960000), (2, 4, -6517/48000), (3, 0, 1443001/1280000), (3, 1, 98441/480000),
  (3, 2, -199283/2400000), (3, 3, -45619/1920000), (4, 0, 16807/204800), (4, 1, 16807/1920000),
  (4, 2, -319333/76800000), (5, 0, 117649/51200000)]

/-- The manuscript sign for g = 2 in the upper domain. -/
theorem larger_solo_upper_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper .gapTwo x y := by
  have heq : evaluate terms_larger_solo_upper_gap_two x y =
      gainPolynomial false true .upper .gapTwo x y := by
    norm_num [evaluate, terms_larger_solo_upper_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_gap_two_large : List Term := [
  (0, 0, 194820649/32000000), (0, 1, 67181/800000), (0, 2, -108887229/32000000),
  (0, 3, -5687013/1600000), (0, 4, 200739/80000), (0, 5, -6897/4000),
  (1, 0, 195745753/32000000), (1, 1, 327789/320000), (1, 2, -12075399/12800000),
  (1, 3, -89117/50000), (1, 4, 36883/160000), (1, 5, -1463/4000), (2, 0, 59070627/25600000),
  (2, 1, 150381/320000), (2, 2, -2694853/12800000), (2, 3, -2320787/9600000),
  (2, 4, -34349/960000), (2, 5, -931/48000), (3, 0, 5761371/12800000), (3, 1, 55909/640000),
  (3, 2, -542969/15360000), (3, 3, -82663/4800000), (3, 4, -6517/1920000),
  (4, 0, 4866827/102400000), (4, 1, 55223/7680000), (4, 2, -938791/307200000),
  (4, 3, -45619/76800000), (5, 0, 1327753/512000000), (5, 1, 16807/76800000),
  (5, 2, -319333/3072000000), (6, 0, 117649/2048000000)]

/-- The manuscript sign for g = 2, M >= 5 in the upper domain. -/
theorem larger_solo_upper_gap_two_large (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper .gapTwoLarge x y := by
  have heq : evaluate terms_larger_solo_upper_gap_two_large x y =
      gainPolynomial false true .upper .gapTwoLarge x y := by
    norm_num [evaluate, terms_larger_solo_upper_gap_two_large, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_solo_upper_gap_one_large : List Term := [
  (0, 0, 2012627139/32000000), (0, 1, 5138991/800000), (0, 2, -1224159519/32000000),
  (0, 3, -61757143/1600000), (0, 4, 2208129/80000), (0, 5, -75867/4000),
  (1, 0, 2122403283/32000000), (1, 1, 3605679/320000), (1, 2, -133949389/12800000),
  (1, 3, -980287/50000), (1, 4, 405713/160000), (1, 5, -16093/4000),
  (2, 0, 649776897/25600000), (2, 1, 1654191/320000), (2, 2, -29643383/12800000),
  (2, 3, -25528657/9600000), (2, 4, -377839/960000), (2, 5, -10241/48000),
  (3, 0, 63375081/12800000), (3, 1, 614999/640000), (3, 2, -5972659/15360000),
  (3, 3, -909293/4800000), (3, 4, -71687/1920000), (4, 0, 53535097/102400000),
  (4, 1, 607453/7680000), (4, 2, -10326701/307200000), (4, 3, -501809/76800000),
  (5, 0, 14605283/512000000), (5, 1, 184877/76800000), (5, 2, -3512663/3072000000),
  (6, 0, 1294139/2048000000)]

/-- The manuscript sign for g = 1, M >= 6 in the upper domain. -/
theorem larger_solo_upper_gap_one_large (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false true .upper .gapOneLarge x y := by
  have heq : evaluate terms_larger_solo_upper_gap_one_large x y =
      gainPolynomial false true .upper .gapOneLarge x y := by
    norm_num [evaluate, terms_larger_solo_upper_gap_one_large, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 5) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_c_1 : List Term := [
  (0, 0, 1), (1, 0, 5/6), (1, 1, -5/6), (2, 0, -19/120), (2, 2, 19/120)]

/-- The manuscript sign for ('C', 1) in the lower domain. -/
theorem larger_paired_lower_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower (.coefficient 1) x y := by
  have heq : evaluate terms_larger_paired_lower_c_1 x y =
      gainPolynomial false false .lower (.coefficient 1) x y := by
    norm_num [evaluate, terms_larger_paired_lower_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_e_difference_1 : List Term := [
  (0, 0, 2), (1, 0, -1/6), (1, 1, -5/6), (2, 0, -19/120), (2, 2, 19/120)]

/-- The manuscript sign for ('E difference', 1) in the lower domain. -/
theorem larger_paired_lower_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower (.increment 1) x y := by
  have heq : evaluate terms_larger_paired_lower_e_difference_1 x y =
      gainPolynomial false false .lower (.increment 1) x y := by
    norm_num [evaluate, terms_larger_paired_lower_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_first : List Term := [
  (0, 0, 1), (1, 0, -1/6), (1, 1, -5/6), (2, 0, -19/120), (2, 2, 19/120)]

/-- The manuscript sign for E1 in the lower domain. -/
theorem larger_paired_lower_first (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower .first x y := by
  have heq : evaluate terms_larger_paired_lower_first x y =
      gainPolynomial false false .lower .first x y := by
    norm_num [evaluate, terms_larger_paired_lower_first, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_c_2 : List Term := [
  (0, 0, 1), (1, 0, -1), (1, 1, 1), (2, 0, 1/9), (2, 1, 13/18), (2, 2, -5/6), (3, 0, 19/360),
  (3, 1, -19/180), (3, 2, -19/180), (3, 3, 19/120), (4, 0, -361/7200), (4, 2, 361/7200)]

/-- The manuscript sign for ('C', 2) in the lower domain. -/
theorem larger_paired_lower_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower (.coefficient 2) x y := by
  have heq : evaluate terms_larger_paired_lower_c_2 x y =
      gainPolynomial false false .lower (.coefficient 2) x y := by
    norm_num [evaluate, terms_larger_paired_lower_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_e_difference_2 : List Term := [
  (1, 0, 1/6), (1, 1, 11/6), (2, 0, 37/360), (2, 1, -1/9), (2, 2, -119/120), (3, 0, -19/180),
  (3, 1, -19/180), (3, 2, 19/360), (3, 3, 19/120), (4, 0, -361/7200), (4, 2, 361/7200)]

/-- The manuscript sign for ('E difference', 2) in the lower domain. -/
theorem larger_paired_lower_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower (.increment 2) x y := by
  have heq : evaluate terms_larger_paired_lower_e_difference_2 x y =
      gainPolynomial false false .lower (.increment 2) x y := by
    norm_num [evaluate, terms_larger_paired_lower_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_c_3 : List Term := [
  (0, 0, 1), (1, 0, -5/6), (1, 1, 5/6), (2, 0, 37/360), (2, 1, -17/18), (2, 2, 101/120),
  (3, 0, -37/540), (3, 1, 137/1080), (3, 2, 31/40), (3, 3, -5/6), (4, 0, 19/7200),
  (4, 1, 19/540), (4, 2, -1957/21600), (4, 3, -19/180), (4, 4, 19/120), (5, 1, -361/10800),
  (5, 2, -361/21600), (5, 3, 361/7200), (6, 0, -6859/432000), (6, 2, 6859/432000)]

/-- The manuscript sign for ('C', 3) in the lower domain. -/
theorem larger_paired_lower_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower (.coefficient 3) x y := by
  have heq : evaluate terms_larger_paired_lower_c_3 x y =
      gainPolynomial false false .lower (.coefficient 3) x y := by
    norm_num [evaluate, terms_larger_paired_lower_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_e_difference_3 : List Term := [
  (1, 0, 1/6), (1, 1, -1/6), (2, 0, 19/120), (2, 1, 1/6), (2, 2, 67/40), (3, 0, -1/54),
  (3, 1, 131/1080), (3, 2, -1/9), (3, 3, -119/120), (4, 0, -19/360), (4, 1, -19/270),
  (4, 2, -19/216), (4, 3, 19/360), (4, 4, 19/120), (5, 0, -361/7200), (5, 1, -361/10800),
  (5, 2, 361/10800), (5, 3, 361/7200), (6, 0, -6859/432000), (6, 2, 6859/432000)]

/-- The manuscript sign for ('E difference', 3) in the lower domain. -/
theorem larger_paired_lower_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower (.increment 3) x y := by
  have heq : evaluate terms_larger_paired_lower_e_difference_3 x y =
      gainPolynomial false false .lower (.increment 3) x y := by
    norm_num [evaluate, terms_larger_paired_lower_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_c_4 : List Term := [
  (0, 0, 1), (1, 0, -2/3), (1, 1, 2/3), (2, 0, 3/20), (2, 1, -2/3), (2, 2, 31/60),
  (3, 0, -151/1080), (3, 1, 91/1080), (3, 2, 77/360), (3, 3, -19/120), (4, 0, 1/81),
  (4, 1, -41/648), (4, 2, 149/540), (4, 3, -9/40), (5, 0, -1349/64800), (5, 1, 133/7200),
  (5, 2, 12863/64800), (5, 3, -5377/21600), (5, 4, 19/360), (6, 0, -361/24000),
  (6, 2, -3971/216000), (6, 3, -361/21600), (6, 4, 361/7200), (7, 0, -6859/1296000),
  (7, 1, -6859/648000), (7, 3, 6859/432000), (8, 0, -130321/25920000), (8, 2, 130321/25920000)]

/-- The manuscript sign for ('C', 4) in the lower domain. -/
theorem larger_paired_lower_c_4 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower (.coefficient 4) x y := by
  have heq : evaluate terms_larger_paired_lower_c_4 x y =
      gainPolynomial false false .lower (.coefficient 4) x y := by
    norm_num [evaluate, terms_larger_paired_lower_c_4, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 8) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_e_difference_4 : List Term := [
  (1, 0, 1/6), (1, 1, -1/6), (2, 0, 77/360), (2, 1, 1/9), (2, 2, -13/40), (3, 0, 47/540),
  (3, 1, 67/540), (3, 2, 401/360), (3, 3, 27/40), (4, 0, -571/64800), (4, 1, 37/1620),
  (4, 2, 613/2400), (4, 3, -10/9), (4, 4, -19/120), (5, 0, -4769/64800), (5, 1, -133/7200),
  (5, 2, 4123/32400), (5, 3, -133/540), (5, 4, 19/90), (6, 0, -21299/432000),
  (6, 1, -361/10800), (6, 2, -361/432000), (6, 3, 361/10800), (6, 4, 361/7200),
  (7, 0, -6859/324000), (7, 1, -6859/648000), (7, 2, 6859/432000), (7, 3, 6859/432000),
  (8, 0, -130321/25920000), (8, 2, 130321/25920000)]

/-- The manuscript sign for ('E difference', 4) in the lower domain. -/
theorem larger_paired_lower_e_difference_4 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower (.increment 4) x y := by
  have heq : evaluate terms_larger_paired_lower_e_difference_4 x y =
      gainPolynomial false false .lower (.increment 4) x y := by
    norm_num [evaluate, terms_larger_paired_lower_e_difference_4, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 8) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_next_coefficient : List Term := [
  (1, 0, 1/6), (1, 1, -1/6), (2, 0, 37/360), (2, 1, 2/9), (2, 2, -13/40), (3, 0, -1/360),
  (3, 1, -1/360), (3, 2, -241/360), (3, 3, 27/40), (4, 0, 29/32400), (4, 1, -2/81),
  (4, 2, 827/10800), (4, 3, 19/180), (4, 4, -19/120), (5, 0, -7807/194400),
  (5, 1, 1087/194400), (5, 2, 10349/64800), (5, 3, -901/7200), (6, 0, -589/194400),
  (6, 1, -1349/97200), (6, 2, 29849/194400), (6, 3, -4997/32400), (6, 4, 19/1080),
  (7, 0, -361/31104), (7, 1, 2527/432000), (7, 2, 220571/3888000), (7, 3, -36461/432000),
  (7, 4, 361/10800), (8, 0, -253783/38880000), (8, 1, -6859/1944000), (8, 2, -75449/12960000),
  (8, 4, 6859/432000), (9, 0, -130321/38880000), (9, 1, -130321/38880000),
  (9, 2, 130321/77760000), (9, 3, 130321/25920000), (10, 0, -2476099/1555200000),
  (10, 2, 2476099/1555200000)]

/-- The manuscript sign for C5-C4 in the lower domain. -/
theorem larger_paired_lower_next_coefficient (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower .nextCoefficient x y := by
  have heq : evaluate terms_larger_paired_lower_next_coefficient x y =
      gainPolynomial false false .lower .nextCoefficient x y := by
    norm_num [evaluate, terms_larger_paired_lower_next_coefficient, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 10) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_gap_at_least_three : List Term := [
  (2, 0, 121/360), (2, 1, -7/36), (2, 2, -17/120), (3, 0, -137/2160), (3, 1, 55/432),
  (3, 2, -811/720), (3, 3, 17/16), (4, 0, 143/10800), (4, 1, 133/4320), (4, 2, 187/800),
  (4, 3, -1/1440), (4, 4, -133/480), (5, 0, -5927/97200), (5, 1, 2339/97200),
  (5, 2, 5803/16200), (5, 3, -101/270), (5, 4, 19/360), (6, 0, -35131/1944000),
  (6, 1, -1349/97200), (6, 2, 262751/1944000), (6, 3, -11077/64800), (6, 4, 1463/21600),
  (7, 0, -32851/1944000), (7, 1, -6137/1296000), (7, 2, 220571/3888000), (7, 3, -14801/216000),
  (7, 4, 361/10800), (8, 0, -898529/77760000), (8, 1, -6859/1944000), (8, 2, -6859/8640000),
  (8, 4, 6859/432000), (9, 0, -130321/38880000), (9, 1, -130321/38880000),
  (9, 2, 130321/77760000), (9, 3, 130321/25920000), (10, 0, -2476099/1555200000),
  (10, 2, 2476099/1555200000)]

/-- The manuscript sign for g >= 3 in the lower domain. -/
theorem larger_paired_lower_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower .gapAtLeastThree x y := by
  have heq : evaluate terms_larger_paired_lower_gap_at_least_three x y =
      gainPolynomial false false .lower .gapAtLeastThree x y := by
    norm_num [evaluate, terms_larger_paired_lower_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 10) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_gap_two : List Term := [
  (1, 0, 1/2), (1, 1, -1/2), (2, 0, 151/360), (2, 1, -4/9), (2, 2, 1/40), (3, 0, 743/1080),
  (3, 1, -863/1080), (3, 2, -389/360), (3, 3, 143/120), (4, 0, 2011/3600), (4, 1, -233/360),
  (4, 2, -4831/3600), (4, 3, 629/360), (4, 4, -19/60), (5, 0, 49657/97200),
  (5, 1, 28079/97200), (5, 2, -13213/8100), (5, 3, 677/540), (5, 4, -19/45),
  (6, 0, -155777/648000), (6, 1, 34469/97200), (6, 2, -2633209/1944000), (6, 3, 99923/64800),
  (6, 4, -6517/21600), (7, 0, -288713/1944000), (7, 1, 202663/1296000), (7, 2, 1113371/777600),
  (7, 3, -700343/648000), (7, 4, -323/900), (8, 0, -15820289/77760000), (8, 1, 1433/194400),
  (8, 2, 28496663/25920000), (8, 3, -397573/324000), (8, 4, 139859/432000),
  (9, 0, -374813/3888000), (9, 1, -205789/4320000), (9, 2, 29849779/77760000),
  (9, 3, -12283519/25920000), (9, 4, 16853/72000), (10, 0, -11267171/172800000),
  (10, 1, -50179/2160000), (10, 2, 60558833/518400000), (10, 3, -1645799/12960000),
  (10, 4, 21299/216000), (11, 0, -8553173/259200000), (11, 1, -89167/6480000),
  (11, 2, 1282633/259200000), (11, 3, 130321/12960000), (11, 4, 6859/216000),
  (12, 0, -7688939/777600000), (12, 1, -130321/19440000), (12, 2, 1694173/259200000),
  (12, 3, 130321/12960000), (13, 0, -2476099/777600000), (13, 2, 2476099/777600000)]

/-- The manuscript sign for g = 2 in the lower domain. -/
theorem larger_paired_lower_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower .gapTwo x y := by
  have heq : evaluate terms_larger_paired_lower_gap_two x y =
      gainPolynomial false false .lower .gapTwo x y := by
    norm_num [evaluate, terms_larger_paired_lower_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 13) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_gap_two_large : List Term := [
  (1, 0, 1/6), (1, 1, -1/6), (2, 0, 89/180), (2, 1, -5/18), (2, 2, -13/60), (3, 0, 1/48),
  (3, 1, 5/48), (3, 2, -397/240), (3, 3, 367/240), (4, 0, 593/12960), (4, 1, 233/6480),
  (4, 2, 103/4320), (4, 3, 209/720), (4, 4, -19/48), (5, 0, -9887/97200), (5, 1, 1997/97200),
  (5, 2, 10739/32400), (5, 3, -901/3600), (6, 0, -4987/145800), (6, 1, -19661/583200),
  (6, 2, 23729/64800), (6, 3, -2701/8100), (6, 4, 19/540), (7, 0, -82099/1944000),
  (7, 1, -20311/11664000), (7, 2, 2510299/11664000), (7, 3, -474259/1944000), (7, 4, 589/8100),
  (8, 0, -118769/5184000), (8, 1, -110827/11664000), (8, 2, 2842153/46656000),
  (8, 3, -299269/3888000), (8, 4, 10469/216000), (9, 0, -2928793/233280000),
  (9, 1, -281219/46656000), (9, 2, 4520081/233280000), (9, 3, -48013/2880000),
  (9, 4, 6859/432000), (10, 0, -2476099/388800000), (10, 1, -130321/58320000),
  (10, 2, 2215457/1166400000), (10, 3, 130321/77760000), (10, 4, 130321/25920000),
  (11, 0, -2476099/1555200000), (11, 1, -2476099/2332800000), (11, 2, 2476099/2332800000),
  (11, 3, 2476099/1555200000), (12, 0, -47045881/93312000000), (12, 2, 47045881/93312000000)]

/-- The manuscript sign for g = 2, M >= 5 in the lower domain. -/
theorem larger_paired_lower_gap_two_large (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower .gapTwoLarge x y := by
  have heq : evaluate terms_larger_paired_lower_gap_two_large x y =
      gainPolynomial false false .lower .gapTwoLarge x y := by
    norm_num [evaluate, terms_larger_paired_lower_gap_two_large, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 12) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_lower_gap_one_large : List Term := [
  (1, 0, 1/2), (1, 1, 1/6), (2, 0, 211/360), (2, 1, 2/9), (2, 2, -11/24), (3, 0, 79/72),
  (3, 1, 19/360), (3, 2, -8/3), (3, 3, 28/15), (4, 0, 14057/12960), (4, 1, 217/810),
  (4, 2, -17087/4320), (4, 3, 617/180), (4, 4, -19/40), (5, 0, 24997/24300),
  (5, 1, 23837/97200), (5, 2, -28519/8100), (5, 3, 12199/3600), (5, 4, -19/24),
  (6, 0, -31271/291600), (6, 1, 135343/583200), (6, 2, -36589/12960), (6, 3, 45439/16200),
  (6, 4, -817/1080), (7, 0, 3788803/5832000), (7, 1, -1179557/3888000),
  (7, 2, -26148581/11664000), (7, 3, 4330181/1944000), (7, 4, -10507/16200),
  (8, 0, -11479273/46656000), (8, 1, 2810191/11664000), (8, 2, -854749/622080),
  (8, 3, 296503/155520), (8, 4, -341753/648000), (9, 0, -25129921/77760000),
  (9, 1, 796237/46656000), (9, 2, 469967971/233280000), (9, 3, -32282077/25920000),
  (9, 4, -120023/259200), (10, 0, -505761077/1166400000), (10, 1, -2453699/38880000),
  (10, 2, 2319035717/1166400000), (10, 3, -143156261/77760000), (10, 4, 9059561/25920000),
  (11, 0, -1111033793/4665600000), (11, 1, -250766879/2332800000),
  (11, 2, 1032854149/777600000), (11, 3, -2079578701/1555200000), (11, 4, 170183/480000),
  (12, 0, -1781436409/10368000000), (12, 1, -47977489/1166400000),
  (12, 2, 55749067721/93312000000), (12, 3, -173319767/259200000), (12, 4, 1227647/4320000),
  (13, 0, -4099234781/46656000000), (13, 1, -43915289/1166400000),
  (13, 2, 7815664801/46656000000), (13, 3, -140552101/777600000), (13, 4, 1798141/12960000),
  (14, 0, -1961392781/46656000000), (14, 1, -7249963/388800000),
  (14, 2, 2131358801/46656000000), (14, 3, -6948167/259200000), (14, 4, 541861/12960000),
  (15, 0, -789875581/46656000000), (15, 1, -7688939/1166400000),
  (15, 2, 107775467/15552000000), (15, 3, 1694173/259200000), (15, 4, 130321/12960000),
  (16, 0, -195611821/46656000000), (16, 1, -2476099/1166400000),
  (16, 2, 146089841/46656000000), (16, 3, 2476099/777600000), (17, 0, -47045881/46656000000),
  (17, 2, 47045881/46656000000)]

/-- The manuscript sign for g = 1, M >= 6 in the lower domain. -/
theorem larger_paired_lower_gap_one_large (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .lower .gapOneLarge x y := by
  have heq : evaluate terms_larger_paired_lower_gap_one_large x y =
      gainPolynomial false false .lower .gapOneLarge x y := by
    norm_num [evaluate, terms_larger_paired_lower_gap_one_large, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 17) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_c_1 : List Term := [
  (0, 0, 67/40), (0, 1, -5/6), (0, 2, 19/120), (1, 0, -7/80)]

/-- The manuscript sign for ('C', 1) in the upper domain. -/
theorem larger_paired_upper_c_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper (.coefficient 1) x y := by
  have heq : evaluate terms_larger_paired_upper_c_1 x y =
      gainPolynomial false false .upper (.coefficient 1) x y := by
    norm_num [evaluate, terms_larger_paired_upper_c_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_e_difference_1 : List Term := [
  (0, 0, 67/40), (0, 1, -5/6), (0, 2, 19/120), (1, 0, -7/80)]

/-- The manuscript sign for ('E difference', 1) in the upper domain. -/
theorem larger_paired_upper_e_difference_1 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper (.increment 1) x y := by
  have heq : evaluate terms_larger_paired_upper_e_difference_1 x y =
      gainPolynomial false false .upper (.increment 1) x y := by
    norm_num [evaluate, terms_larger_paired_upper_e_difference_1, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 1) (n := 2) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_c_2 : List Term := [
  (0, 0, 91/800), (0, 1, 97/60), (0, 2, -711/800), (0, 3, 19/120), (1, 0, -21/800),
  (1, 1, -7/120), (1, 2, 133/4800), (2, 0, -49/3200)]

/-- The manuscript sign for ('C', 2) in the upper domain. -/
theorem larger_paired_upper_c_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper (.coefficient 2) x y := by
  have heq : evaluate terms_larger_paired_upper_c_2 x y =
      gainPolynomial false false .upper (.coefficient 2) x y := by
    norm_num [evaluate, terms_larger_paired_upper_c_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_e_difference_2 : List Term := [
  (0, 0, 91/800), (0, 1, 97/60), (0, 2, -711/800), (0, 3, 19/120), (1, 0, -21/800),
  (1, 1, -7/120), (1, 2, 133/4800), (2, 0, -49/3200)]

/-- The manuscript sign for ('E difference', 2) in the upper domain. -/
theorem larger_paired_upper_e_difference_2 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper (.increment 2) x y := by
  have heq : evaluate terms_larger_paired_upper_e_difference_2 x y =
      gainPolynomial false false .upper (.increment 2) x y := by
    norm_num [evaluate, terms_larger_paired_upper_e_difference_2, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 2) (n := 3) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_c_3 : List Term := [
  (0, 0, 3003/16000), (0, 1, 7/400), (0, 2, 73211/48000), (0, 3, -711/800), (0, 4, 19/120),
  (1, 0, -749/32000), (1, 1, 7/600), (1, 2, -357/16000), (1, 3, 133/4800), (2, 0, -1911/64000),
  (2, 1, -49/4800), (2, 2, 931/192000), (3, 0, -343/128000)]

/-- The manuscript sign for ('C', 3) in the upper domain. -/
theorem larger_paired_upper_c_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper (.coefficient 3) x y := by
  have heq : evaluate terms_larger_paired_upper_c_3 x y =
      gainPolynomial false false .upper (.coefficient 3) x y := by
    norm_num [evaluate, terms_larger_paired_upper_c_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_e_difference_3 : List Term := [
  (0, 0, 3003/16000), (0, 1, 7/400), (0, 2, 73211/48000), (0, 3, -711/800), (0, 4, 19/120),
  (1, 0, -749/32000), (1, 1, 7/600), (1, 2, -357/16000), (1, 3, 133/4800), (2, 0, -1911/64000),
  (2, 1, -49/4800), (2, 2, 931/192000), (3, 0, -343/128000)]

/-- The manuscript sign for ('E difference', 3) in the upper domain. -/
theorem larger_paired_upper_e_difference_3 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper (.increment 3) x y := by
  have heq : evaluate terms_larger_paired_upper_e_difference_3 x y =
      gainPolynomial false false .upper (.increment 3) x y := by
    norm_num [evaluate, terms_larger_paired_upper_e_difference_3, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 3) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_c_4 : List Term := [
  (0, 0, 99099/320000), (0, 1, 231/8000), (0, 2, 381321/320000), (0, 3, -30389/48000),
  (0, 4, 247/2400), (1, 0, -231/40000), (1, 1, 357/16000), (1, 2, 273791/1920000),
  (1, 3, -1757/16000), (1, 4, 133/4800), (2, 0, -34153/640000), (2, 1, -1421/96000),
  (2, 2, 5243/1280000), (2, 3, 931/192000), (3, 0, -3087/320000), (3, 1, -343/192000),
  (3, 2, 6517/7680000), (4, 0, -2401/5120000)]

/-- The manuscript sign for ('C', 4) in the upper domain. -/
theorem larger_paired_upper_c_4 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper (.coefficient 4) x y := by
  have heq : evaluate terms_larger_paired_upper_c_4 x y =
      gainPolynomial false false .upper (.coefficient 4) x y := by
    norm_num [evaluate, terms_larger_paired_upper_c_4, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_e_difference_4 : List Term := [
  (0, 0, 99099/320000), (0, 1, 231/8000), (0, 2, 381321/320000), (0, 3, -30389/48000),
  (0, 4, 247/2400), (1, 0, -231/40000), (1, 1, 357/16000), (1, 2, 273791/1920000),
  (1, 3, -1757/16000), (1, 4, 133/4800), (2, 0, -34153/640000), (2, 1, -1421/96000),
  (2, 2, 5243/1280000), (2, 3, 931/192000), (3, 0, -3087/320000), (3, 1, -343/192000),
  (3, 2, 6517/7680000), (4, 0, -2401/5120000)]

/-- The manuscript sign for ('E difference', 4) in the upper domain. -/
theorem larger_paired_upper_e_difference_4 (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper (.increment 4) x y := by
  have heq : evaluate terms_larger_paired_upper_e_difference_4 x y =
      gainPolynomial false false .upper (.increment 4) x y := by
    norm_num [evaluate, terms_larger_paired_upper_e_difference_4, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 4) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_next_coefficient : List Term := [
  (0, 0, 1288287/6400000), (0, 1, 3003/160000), (0, 2, -3522827/6400000),
  (0, 3, 134981/320000), (0, 4, -1463/16000), (1, 0, 129129/2560000), (1, 1, 3129/160000),
  (1, 2, 512939/2400000), (1, 3, -349769/1920000), (1, 4, 1729/48000), (2, 0, -18277/512000),
  (2, 1, -343/60000), (2, 2, 1060507/38400000), (2, 3, -61691/3840000), (2, 4, 931/192000),
  (3, 0, -79919/5120000), (3, 1, -2401/640000), (3, 2, 24353/19200000), (3, 3, 6517/7680000),
  (4, 0, -40817/20480000), (4, 1, -2401/7680000), (4, 2, 45619/307200000),
  (5, 0, -16807/204800000)]

/-- The manuscript sign for C5-C4 in the upper domain. -/
theorem larger_paired_upper_next_coefficient (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper .nextCoefficient x y := by
  have heq : evaluate terms_larger_paired_upper_next_coefficient x y =
      gainPolynomial false false .upper .nextCoefficient x y := by
    norm_num [evaluate, terms_larger_paired_upper_next_coefficient, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_gap_at_least_three : List Term := [
  (0, 0, 1110267/6400000), (0, 1, -18131/480000), (0, 2, -9249221/19200000),
  (0, 3, 435163/960000), (0, 4, -5149/48000), (1, 0, 45269/512000), (1, 1, 10199/160000),
  (1, 2, 930237/3200000), (1, 3, -560609/1920000), (1, 4, 3059/48000), (2, 0, -227997/2560000),
  (2, 1, -3283/160000), (2, 2, 1217797/38400000), (2, 3, -14357/1280000), (2, 4, 931/192000),
  (3, 0, -129311/5120000), (3, 1, -10633/1920000), (3, 2, 27097/12800000),
  (3, 3, 6517/7680000), (4, 0, -50421/20480000), (4, 1, -2401/7680000),
  (4, 2, 45619/307200000), (5, 0, -16807/204800000)]

/-- The manuscript sign for g >= 3 in the upper domain. -/
theorem larger_paired_upper_gap_at_least_three (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper .gapAtLeastThree x y := by
  have heq : evaluate terms_larger_paired_upper_gap_at_least_three x y =
      gainPolynomial false false .upper .gapAtLeastThree x y := by
    norm_num [evaluate, terms_larger_paired_upper_gap_at_least_three, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_gap_two : List Term := [
  (0, 0, 12011869/6400000), (0, 1, -803917/480000), (0, 2, -14954849/6400000),
  (0, 3, 2732141/960000), (0, 4, -11381/16000), (1, 0, 339283/512000), (1, 1, 60893/160000),
  (1, 2, 6581659/3200000), (1, 3, -3924263/1920000), (1, 4, 21413/48000),
  (2, 0, -1595979/2560000), (2, 1, -22981/160000), (2, 2, 8524579/38400000),
  (2, 3, -100499/1280000), (2, 4, 6517/192000), (3, 0, -905177/5120000),
  (3, 1, -74431/1920000), (3, 2, 189679/12800000), (3, 3, 45619/7680000),
  (4, 0, -352947/20480000), (4, 1, -16807/7680000), (4, 2, 319333/307200000),
  (5, 0, -117649/204800000)]

/-- The manuscript sign for g = 2 in the upper domain. -/
theorem larger_paired_upper_gap_two (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper .gapTwo x y := by
  have heq : evaluate terms_larger_paired_upper_gap_two x y =
      gainPolynomial false false .upper .gapTwo x y := by
    norm_num [evaluate, terms_larger_paired_upper_gap_two, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 5) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_gap_two_large : List Term := [
  (0, 0, 64718811/128000000), (0, 1, -3245323/9600000), (0, 2, -326544293/384000000),
  (0, 3, 5768793/6400000), (0, 4, -69939/320000), (1, 0, 26479397/128000000),
  (1, 1, 99099/1280000), (1, 2, 29127287/51200000), (1, 3, -4979989/9600000),
  (1, 4, 205751/1920000), (2, 0, -14247387/102400000), (2, 1, -33957/1280000),
  (2, 2, 5871817/51200000), (2, 3, -2672803/38400000), (2, 4, 73549/3840000),
  (3, 0, -2931621/51200000), (3, 1, -6517/512000), (3, 2, 2777957/307200000),
  (3, 3, -7203/12800000), (3, 4, 6517/7680000), (4, 0, -3474247/409600000),
  (4, 1, -45619/30720000), (4, 2, 50421/81920000), (4, 3, 45619/307200000),
  (5, 0, -1159683/2048000000), (5, 1, -16807/307200000), (5, 2, 319333/12288000000),
  (6, 0, -117649/8192000000)]

/-- The manuscript sign for g = 2, M >= 5 in the upper domain. -/
theorem larger_paired_upper_gap_two_large (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper .gapTwoLarge x y := by
  have heq : evaluate terms_larger_paired_upper_gap_two_large x y =
      gainPolynomial false false .upper .gapTwoLarge x y := by
    norm_num [evaluate, terms_larger_paired_upper_gap_two_large, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁


private def terms_larger_paired_upper_gap_one_large : List Term := [
  (0, 0, 419106921/128000000), (0, 1, 2767149/3200000), (0, 2, -1393595741/128000000),
  (0, 3, 198370169/19200000), (0, 4, -2383987/960000), (1, 0, 229673367/128000000),
  (1, 1, 1090089/1280000), (1, 2, 318160157/51200000), (1, 3, -54779879/9600000),
  (1, 4, 2263261/1920000), (2, 0, -156721257/102400000), (2, 1, -373527/1280000),
  (2, 2, 64589987/51200000), (2, 3, -29400833/38400000), (2, 4, 809039/3840000),
  (3, 0, -32247831/51200000), (3, 1, -71687/512000), (3, 2, 30557527/307200000),
  (3, 3, -79233/12800000), (3, 4, 71687/7680000), (4, 0, -38216717/409600000),
  (4, 1, -501809/30720000), (4, 2, 554631/81920000), (4, 3, 501809/307200000),
  (5, 0, -12756513/2048000000), (5, 1, -184877/307200000), (5, 2, 3512663/12288000000),
  (6, 0, -1294139/8192000000)]

/-- The manuscript sign for g = 1, M >= 6 in the upper domain. -/
theorem larger_paired_upper_gap_one_large (x y : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 ≤ gainPolynomial false false .upper .gapOneLarge x y := by
  have heq : evaluate terms_larger_paired_upper_gap_one_large x y =
      gainPolynomial false false .upper .gapOneLarge x y := by
    norm_num [evaluate, terms_larger_paired_upper_gap_one_large, gainPolynomial, parameters, path, testRate,
      gainCoefficient, initialSequence, prefixSum, accumulated, bracket]; ring
  rw [← heq]
  exact nonneg_of_certificate (m := 6) (n := 4) (by decide +kernel) hx₀ hx₁ hy₀ hy₁

#print axioms three_solo_lower_c_1
#print axioms three_solo_lower_e_difference_1
#print axioms three_solo_lower_first
#print axioms three_solo_lower_c_2
#print axioms three_solo_lower_e_difference_2
#print axioms three_solo_lower_c_3
#print axioms three_solo_lower_e_difference_3
#print axioms three_solo_lower_gap_at_least_three
#print axioms three_solo_lower_gap_two
#print axioms three_solo_middle_c_1
#print axioms three_solo_middle_e_difference_1
#print axioms three_solo_middle_first
#print axioms three_solo_middle_c_2
#print axioms three_solo_middle_e_difference_2
#print axioms three_solo_middle_c_3
#print axioms three_solo_middle_e_difference_3
#print axioms three_solo_middle_gap_at_least_three
#print axioms three_solo_middle_gap_two
#print axioms three_solo_upper_c_1
#print axioms three_solo_upper_e_difference_1
#print axioms three_solo_upper_first
#print axioms three_solo_upper_c_2
#print axioms three_solo_upper_e_difference_2
#print axioms three_solo_upper_c_3
#print axioms three_solo_upper_e_difference_3
#print axioms three_solo_upper_gap_at_least_three
#print axioms three_solo_upper_gap_two
#print axioms three_paired_lower_c_1
#print axioms three_paired_lower_e_difference_1
#print axioms three_paired_lower_first
#print axioms three_paired_lower_c_2
#print axioms three_paired_lower_e_difference_2
#print axioms three_paired_lower_c_3
#print axioms three_paired_lower_e_difference_3
#print axioms three_paired_lower_gap_at_least_three
#print axioms three_paired_lower_gap_two
#print axioms three_paired_middle_c_1
#print axioms three_paired_middle_e_difference_1
#print axioms three_paired_middle_first
#print axioms three_paired_middle_c_2
#print axioms three_paired_middle_e_difference_2
#print axioms three_paired_middle_c_3
#print axioms three_paired_middle_e_difference_3
#print axioms three_paired_middle_gap_at_least_three
#print axioms three_paired_middle_gap_two
#print axioms three_paired_upper_c_1
#print axioms three_paired_upper_e_difference_1
#print axioms three_paired_upper_c_2
#print axioms three_paired_upper_e_difference_2
#print axioms three_paired_upper_c_3
#print axioms three_paired_upper_e_difference_3
#print axioms three_paired_upper_gap_at_least_three
#print axioms three_paired_upper_gap_two
#print axioms larger_solo_lower_c_1
#print axioms larger_solo_lower_e_difference_1
#print axioms larger_solo_lower_first
#print axioms larger_solo_lower_c_2
#print axioms larger_solo_lower_e_difference_2
#print axioms larger_solo_lower_c_3
#print axioms larger_solo_lower_e_difference_3
#print axioms larger_solo_lower_c_4
#print axioms larger_solo_lower_e_difference_4
#print axioms larger_solo_lower_next_coefficient
#print axioms larger_solo_lower_gap_at_least_three
#print axioms larger_solo_lower_gap_two
#print axioms larger_solo_lower_gap_two_large
#print axioms larger_solo_lower_gap_one_large
#print axioms larger_solo_upper_c_1
#print axioms larger_solo_upper_e_difference_1
#print axioms larger_solo_upper_first
#print axioms larger_solo_upper_c_2
#print axioms larger_solo_upper_e_difference_2
#print axioms larger_solo_upper_c_3
#print axioms larger_solo_upper_e_difference_3
#print axioms larger_solo_upper_c_4
#print axioms larger_solo_upper_e_difference_4
#print axioms larger_solo_upper_next_coefficient
#print axioms larger_solo_upper_gap_at_least_three
#print axioms larger_solo_upper_gap_two
#print axioms larger_solo_upper_gap_two_large
#print axioms larger_solo_upper_gap_one_large
#print axioms larger_paired_lower_c_1
#print axioms larger_paired_lower_e_difference_1
#print axioms larger_paired_lower_first
#print axioms larger_paired_lower_c_2
#print axioms larger_paired_lower_e_difference_2
#print axioms larger_paired_lower_c_3
#print axioms larger_paired_lower_e_difference_3
#print axioms larger_paired_lower_c_4
#print axioms larger_paired_lower_e_difference_4
#print axioms larger_paired_lower_next_coefficient
#print axioms larger_paired_lower_gap_at_least_three
#print axioms larger_paired_lower_gap_two
#print axioms larger_paired_lower_gap_two_large
#print axioms larger_paired_lower_gap_one_large
#print axioms larger_paired_upper_c_1
#print axioms larger_paired_upper_e_difference_1
#print axioms larger_paired_upper_c_2
#print axioms larger_paired_upper_e_difference_2
#print axioms larger_paired_upper_c_3
#print axioms larger_paired_upper_e_difference_3
#print axioms larger_paired_upper_c_4
#print axioms larger_paired_upper_e_difference_4
#print axioms larger_paired_upper_next_coefficient
#print axioms larger_paired_upper_gap_at_least_three
#print axioms larger_paired_upper_gap_two
#print axioms larger_paired_upper_gap_two_large
#print axioms larger_paired_upper_gap_one_large

end VatterSigns
