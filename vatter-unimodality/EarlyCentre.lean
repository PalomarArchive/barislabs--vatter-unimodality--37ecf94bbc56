module

public import PathCut
public import Centre

/-! The initial range and the first rank beyond an interior cap. -/

@[expose] public section


namespace Vatter

open Set PowerSeries

noncomputable section

private theorem recurrence_nonneg {b t u : ℝ} {f A : ℕ → ℝ} {i : ℕ}
    (hb : 0 ≤ b) (hu : t ≤ u)
    (hrec : ∀ j ≥ 1, A (j + 1) = b * A j + (f (j + 1) - t * f j))
    (hA₁ : 0 ≤ A 1) (hf : ∀ j, 0 ≤ f j)
    (hprev : ∀ j ≥ 2, j ≤ i → u * f (j - 1) ≤ f j) :
    ∀ j ≥ 1, j ≤ i → 0 ≤ A j := by
  intro j hj hji
  induction hj with
  | refl => exact hA₁
  | @step n hn ih =>
      rw [hrec n hn]
      have h := hprev (n + 1) (Nat.succ_le_succ hn) hji
      simp only [Nat.succ_sub_one] at h
      exact add_nonneg (mul_nonneg hb (ih (Nat.le_of_succ_le hji)))
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hu (hf n)).trans h))

private theorem recurrence_lower {b c : ℝ} {A D : ℕ → ℝ} {i : ℕ}
    (hb : b ∈ Icc 0 1) (hbase : c ≤ (1 - b) * A 1)
    (hrec : ∀ j ≥ 1, A (j + 1) = b * A j + D (j + 1))
    (hD : ∀ j ≥ 2, j ≤ i → c ≤ D j) :
    ∀ j ≥ 1, j ≤ i → c ≤ (1 - b) * A j := by
  intro j hj hji
  induction hj with
  | refl => exact hbase
  | @step n hn ih =>
      rw [hrec n hn]
      have h1 := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hji)) hb.1
      have h2 := mul_le_mul_of_nonneg_left (hD (n + 1) (Nat.succ_le_succ hn) hji)
        (sub_nonneg.mpr hb.2)
      linarith only [h1, h2]

private theorem early_decay_scalar {b t u : ℝ} {f A : ℕ → ℝ} {i : ℕ}
    (hb : b ∈ Icc 0 1) (hi : 2 ≤ i)
    (hrec : ∀ j ≥ 1, A (j + 1) = b * A j + (f (j + 1) - t * f j))
    (hA₁ : 0 ≤ A 1) (hf : ∀ j, 0 ≤ f j) (hfpos : 0 < f (i - 1))
    (hmono : ∀ j ≤ i, f j ≤ f i)
    (hprev : ∀ j ≥ 2, j ≤ i → u * f (j - 1) ≤ f j) (hnext : f (i + 1) ≤ u * f i)
    (hn : A i ≤ 0) : A (i + 1) ≤ A i := by
  have hu : u ≤ t := by
    by_contra! h
    have hpos := recurrence_nonneg hb.1 h.le hrec hA₁ hf hprev (i - 1) (by omega) (by omega)
    have hdiff : 0 < f i - t * f (i - 1) := sub_pos.mpr
      ((mul_lt_mul_of_pos_right h hfpos).trans_le (hprev i hi le_rfl))
    have he := hrec (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at he
    exact hn.not_gt (he.symm ▸ add_pos_of_nonneg_of_pos (mul_nonneg hb.1 hpos) hdiff)
  have hbase : (u - t) * f i ≤ (1 - b) * A 1 :=
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (hf i)).trans
      (mul_nonneg (sub_nonneg.mpr hb.2) hA₁)
  have hD (j : ℕ) (hj : 2 ≤ j) (hji : j ≤ i) : (u - t) * f i ≤ f j - t * f (j - 1) := by
    have h := mul_le_mul_of_nonpos_left (hmono (j - 1) (by omega)) (sub_nonpos.mpr hu)
    linarith only [h, hprev j hj hji]
  have hlow := recurrence_lower hb hbase hrec hD i (by omega) le_rfl
  rw [hrec i (by omega)]
  linarith only [hlow, hnext]

private theorem uncapped_ratio_compare (H Y : Word) {j i : ℕ} (hj : 2 ≤ j) (hji : j ≤ i) :
    coeff i (uncappedCentre H Y) / coeff (i - 1) (uncappedCentre H Y) ≤
      coeff j (uncappedCentre H Y) / coeff (j - 1) (uncappedCentre H Y) := by
  have h : Antitone fun n =>
      coeff (n + 2) (uncappedCentre H Y) / coeff (n + 1) (uncappedCentre H Y) :=
    antitone_nat_of_succ_le (uncapped_ratio_step H Y)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  simpa only [Nat.succ_sub_one] using h (show m ≤ n by omega)

/-- A nonpositive smoothed test cannot increase through the finite centre range. -/
theorem early_decay_through_ceiling {M i : ℕ} (hM : 3 ≤ M) (hi : 2 ≤ i) (hiM : i ≤ M)
    {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y) {b : ℝ} (hb : b ∈ Icc 0 1)
    (hn : pathCoeff M b (some (H ++ M :: Y)) i ≤ 0) :
    pathCoeff M b (some (H ++ M :: Y)) (i + 1) ≤ pathCoeff M b (some (H ++ M :: Y)) i := by
  let T : Word := H ++ M :: Y
  let f := profile (some T)
  let u := f i / f (i - 1)
  have hsum : 0 < T.sum := by simp [T]; omega
  have hcap (j : ℕ) (hj : j ≤ M) : coeff j (uncappedCentre H Y) = f j :=
    uncapped_eq_rank M H Y hH hY hj
  have hpos (j : ℕ) (hj : j ≤ M) : 0 < f j := hcap j hj ▸ uncapped_pos H Y j
  have hmono (j : ℕ) (hj : j ≤ i) : f j ≤ f i := by
    rw [← hcap j (hj.trans hiM), ← hcap i hiM]
    exact uncapped_monotone H Y hj
  have hprev (j : ℕ) (hj : 2 ≤ j) (hji : j ≤ i) : u * f (j - 1) ≤ f j := by
    apply (le_div_iff₀ (hpos (j - 1) (by omega))).mp
    unfold u
    rw [← hcap i hiM, ← hcap (i - 1) (by omega), ← hcap j (hji.trans hiM),
      ← hcap (j - 1) (by omega)]
    exact uncapped_ratio_compare H Y hj hji
  have hnext : f (i + 1) ≤ u * f i := (div_le_iff₀ (hpos i hiM)).mp
    ((finite_centre_ratios M H Y hH hY).2 i hi hiM)
  exact early_decay_scalar hb hi
    (fun j hj => filteredCoeff_step b (pathRate b) (pathCorrection M b) (some T) (by omega))
    (pathCoeff_one_nonneg hM hb hsum) (profile_nonneg T) (hpos (i - 1) (by omega))
    hmono hprev hnext hn

def seriesFilter (b t γ : ℝ) (F : PowerSeries ℝ) : PowerSeries ℝ :=
  smoothFactor b t * (F + C γ)

private theorem coeff_seriesFilter_step (b t γ : ℝ) (F : PowerSeries ℝ)
    {j : ℕ} (hj : 1 ≤ j) :
    coeff (j + 1) (seriesFilter b t γ F) = b * coeff j (seriesFilter b t γ F) +
      (coeff (j + 1) F - t * coeff j F) := by
  have h : tiltFactor b * seriesFilter b t γ F = tiltFactor t * (F + C γ) := by
    rw [seriesFilter, ← mul_assoc, tilt_smoothFactor]
  have he := congrArg (coeff (R := ℝ) (j + 1)) h
  simp only [coeff_tilt_succ, map_add, coeff_succ_C, coeff_C_of_ne_zero (show j ≠ 0 by omega),
    add_zero] at he
  exact sub_eq_iff_eq_add'.mp he

private theorem uncapped_le_twice (H Y : Word) (n : ℕ) (hn : 2 ≤ n) :
    coeff n (uncappedCentre H Y) ≤ 2 * coeff (n - 1) (uncappedCentre H Y) := by
  let M := H.sum + Y.sum + n
  let T := H ++ M :: Y
  have hH : Bounded M H := fun a ha => (List.le_sum_of_mem ha).trans (by dsimp [M]; omega)
  have hY : Bounded M Y := fun a ha => (List.le_sum_of_mem ha).trans (by dsimp [M]; omega)
  rw [uncapped_eq_rank M H Y hH hY (by dsimp [M]; omega : n ≤ M),
    uncapped_eq_rank M H Y hH hY (by dsimp [M]; omega : n - 1 ≤ M)]
  have h : profile (some T) (n - 2 + 2) ≤
      realRatio T (n - 2 + 1) * profile (some T) (n - 2 + 1) := by
    unfold profile realRatio
    exact_mod_cast rank_le_ratio_mul T (n - 2)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h
  exact h.trans (mul_le_mul_of_nonneg_right (realRatio_le_two T _) (profile_nonneg T _))

private theorem seriesFilter_centre_first {M : ℕ} (hM : 3 ≤ M) {H Y : Word}
    (hH : Bounded M H) (hY : Bounded M Y) {b : ℝ} (hb : b ∈ Icc 0 1) :
    0 ≤ coeff 1 (seriesFilter b (pathRate b) (pathCorrection M b) (uncappedCentre H Y)) := by
  have hF (j : ℕ) (hj : j ≤ 1) : coeff j (uncappedCentre H Y) = 1 := by
    rw [uncapped_eq_rank M H Y hH hY (by omega : j ≤ M)]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp
    · exact profile_one (by simp; omega)
  have he : coeff 1 (seriesFilter b (pathRate b) (pathCorrection M b) (uncappedCentre H Y)) =
      1 - pathDelta b * (1 + pathCorrection M b) := by
    simp [seriesFilter, coeff_mul_range, Finset.sum_range_succ, hF 0 (by decide), hF 1 le_rfl,
      pathDelta]
    ring
  rw [he]
  exact sub_nonneg.mpr (pathDelta_correction_le_one hM hb)

/-- Smoothing retains the first cap loss and adds the geometric correction to the second. -/
theorem centre_filter_loss {M : ℕ} {H Y : Word} (hH : Bounded M H) (hY : Bounded M Y)
    (hH₁ : 0 < H.sum) (hY₁ : 0 < Y.sum) (b : ℝ) :
    let F := seriesFilter b (pathRate b) (pathCorrection M b) (uncappedCentre H Y)
    (pathCoeff M b (some (H ++ M :: Y)) (M + 1) = coeff (M + 1) F - 1) ∧
      (pathCoeff M b (some (H ++ M :: Y)) (M + 2) = coeff (M + 2) F - 3 + pathDelta b) := by
  let D := ones * hostSeries H * hostSeries Y
  let F := seriesFilter b (pathRate b) (pathCorrection M b) (uncappedCentre H Y)
  have hF : filteredSeries b (pathRate b) (pathCorrection M b) (some (H ++ M :: Y)) =
      F - X ^ (M + 1) * (smoothFactor b (pathRate b) * D) := by
    rw [filteredSeries, optionSeries_some, uncapped_correction M H Y hH hY]
    unfold F seriesFilter D
    ring
  have h0 : coeff 0 D = 1 := by simp [D, coeff_mul_range]
  have h1 : coeff 1 D = 3 := by
    simp [D, coeff_mul_range, Finset.sum_range_succ, profile_one hH₁, profile_one hY₁]
    norm_num
  have hd0 : coeff 0 (smoothFactor b (pathRate b) * D) = 1 := by
    rw [coeff_mul_range, Finset.sum_range_one, Nat.sub_zero, coeff_smooth_zero, h0, mul_one]
  have hd1 : coeff 1 (smoothFactor b (pathRate b) * D) = 3 - pathDelta b := by
    simp [coeff_mul_range, Finset.sum_range_succ, h0, h1, pathDelta]
    ring
  simp only [pathCoeff, filteredCoeff, hF, map_sub, coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self, hd0]
  rw [ite_eq_left (by omega : M + 1 ≤ M + 2), show M + 2 - (M + 1) = 1 by omega, hd1]
  exact ⟨rfl, by ring⟩

private theorem interior_uncapped_upper {M i : ℕ} (hM : 3 ≤ M) (hi : 4 ≤ i) {H Y : Word}
    (hH : Bounded M H) (hY : Bounded M Y) {b : ℝ} (hb : b ∈ Icc 0 1)
    (hn : coeff i (seriesFilter b (pathRate b) (pathCorrection M b) (uncappedCentre H Y)) ≤ 1) :
    let F := seriesFilter b (pathRate b) (pathCorrection M b) (uncappedCentre H Y)
    let A := fun j => coeff j F
    A (i + 1) - A i ≤ 2 - pathDelta b := by
  let f := fun j => coeff j (uncappedCentre H Y)
  let A := fun j => coeff j (seriesFilter b (pathRate b) (pathCorrection M b) (uncappedCentre H Y))
  let t := pathRate b
  let u := f i / f (i - 1)
  have hf (j : ℕ) : 0 < f j := uncapped_pos H Y j
  have hrec (j : ℕ) (hj : 1 ≤ j) : A (j + 1) = b * A j + (f (j + 1) - t * f j) :=
    coeff_seriesFilter_step b t (pathCorrection M b) _ hj
  have hA₁ : 0 ≤ A 1 := seriesFilter_centre_first hM hH hY hb
  have hnext : f (i + 1) ≤ u * f i := (div_le_iff₀ (hf i)).mp
    (by simpa only [Nat.succ_sub_one] using
      uncapped_ratio_compare H Y (by omega : 2 ≤ i) (Nat.le_succ i))
  have hprev (j : ℕ) (hj : 2 ≤ j) (hji : j ≤ i) : u * f (j - 1) ≤ f j :=
    (le_div_iff₀ (hf (j - 1))).mp (uncapped_ratio_compare H Y hj hji)
  have hdelta := pathDelta_bounds hb
  change A (i + 1) - A i ≤ 2 - pathDelta b
  change A i ≤ 1 at hn
  by_cases h : A i ≤ 0
  · have hh := early_decay_scalar hb (by omega : 2 ≤ i) hrec hA₁ (fun j => (hf j).le)
      (hf (i - 1)) (fun _ hj => uncapped_monotone H Y hj) hprev hnext h
    linarith only [hh, hdelta.2]
  have hApos : 0 < A i := lt_of_not_ge h
  by_cases hu : u ≤ t
  · have hd := hnext.trans (mul_le_mul_of_nonneg_right hu (hf i).le)
    rw [hrec i (by omega)]
    have hmul := mul_le_of_le_one_left hApos.le hb.2
    linarith only [hd, hmul, hdelta.2]
  have hut : 0 < u - t := sub_pos.mpr (lt_of_not_ge hu)
  have hf2 (j : ℕ) (hj : 2 ≤ j) : f j ≤ 2 * f (j-1) := uncapped_le_twice H Y j hj
  let d := (u - t) * f (i - 1)
  have hd : 0 ≤ d := mul_nonneg hut.le (hf _).le
  have hAolder := recurrence_nonneg hb.1 (sub_nonneg.mp hut.le) hrec hA₁ (fun j => (hf j).le)
    hprev (i - 2) (by omega) (by omega)
  have hAprev : d / 2 ≤ A (i - 1) := by
    have hr := hrec (i - 2) (by omega)
    rw [show i - 2 + 1 = i - 1 by omega] at hr
    have hh := hprev (i - 1) (by omega) (by omega)
    rw [show i - 1 - 1 = i - 2 by omega] at hh
    have htwo := hf2 (i - 1) (by omega)
    rw [show i - 1 - 1 = i - 2 by omega] at htwo
    have hmul := mul_le_mul_of_nonneg_left htwo hut.le
    unfold d
    linarith only [hr, hh, hmul, mul_nonneg hb.1 hAolder]
  have hAcur : (1 + b/2) * d ≤ A i := by
    have hr := hrec (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hr
    have hmul := mul_le_mul_of_nonneg_left hAprev hb.1
    unfold d at hmul ⊢
    linarith only [hr, hmul, hprev i (by omega) le_rfl]
  have hDnext : f (i + 1) - t * f i ≤ 2 * d := by
    have hmul := mul_le_mul_of_nonneg_left (hf2 i (by omega)) hut.le
    unfold d
    linarith only [hnext, hmul]
  have ha := path_le_linear hb
  have hscale : 2 ≤ (2 - VatterSigns.path b) * (1 + b/2) := by
    have h1 := mul_le_mul_of_nonneg_right ha (by linarith [hb.1] : 0 ≤ 1 + b/2)
    have h2 := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
    linarith only [h1, h2, hb.1]
  have hcoef : 0 ≤ 2 - VatterSigns.path b := by linarith only [ha, hb.2]
  have hD : f (i + 1) - t * f i ≤ (2 - VatterSigns.path b) * A i :=
    (hDnext.trans (mul_le_mul_of_nonneg_right hscale hd)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hAcur hcoef)
  rw [hrec i (by omega)]
  have hc : 0 ≤ 2 - pathDelta b := by linarith only [hdelta.2]
  have he : b - 1 + (2 - VatterSigns.path b) = 2 - pathDelta b := by unfold pathDelta pathRate; ring
  calc
    _ ≤ (2 - pathDelta b) * A i := by rw [← he]; linarith only [hD]
    _ ≤ _ := mul_le_of_le_one_right hc hn

/-- A nonpositive smoothed test cannot increase at the first rank beyond an interior cap. -/
theorem early_decay_interior_first {M : ℕ} (hM : 3 ≤ M) {H Y : Word}
    (hH : Bounded M H) (hY : Bounded M Y) (hH₁ : 0 < H.sum) (hY₁ : 0 < Y.sum)
    {b : ℝ} (hb : b ∈ Icc 0 1) (hn : pathCoeff M b (some (H ++ M :: Y)) (M + 1) ≤ 0) :
    pathCoeff M b (some (H ++ M :: Y)) (M + 2) ≤ pathCoeff M b (some (H ++ M :: Y)) (M + 1) := by
  obtain ⟨h0, h1⟩ := centre_filter_loss hH hY hH₁ hY₁ b
  have hu := interior_uncapped_upper hM (show 4 ≤ M + 1 by omega) hH hY hb
    (by linarith only [h0, hn])
  linarith only [h0, h1, hu]

end

end Vatter
