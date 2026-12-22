module

public import CentreRectangle

/-!
# Uncapping the middle capacity

The uncapped series agrees coefficientwise with the finite hosts whose middle
capacity tends to infinity. Its log-concavity follows from the rectangle lemma
after merging the cumulative ratios of the two arms.
-/

@[expose] public section


namespace Vatter

open PowerSeries

/-- Kernel for a position that can take any positive part. -/
noncomputable def uncappedKernel : PowerSeries ℝ := mk fun n => if n = 0 then -1 else 1

/-- The series with coefficient one at every degree. -/
noncomputable def ones : PowerSeries ℝ := mk fun _ => 1

/-- The stable series of a host with one uncapped middle position. -/
noncomputable def uncappedCentre (H Y : Word) : PowerSeries ℝ :=
  hostSeries H + hostSeries Y + uncappedKernel * hostSeries H * hostSeries Y

private noncomputable def uncappedGain (H : Word) : PowerSeries ℝ :=
  1 + uncappedKernel * hostSeries H

@[simp] theorem coeff_uncappedKernel (n : ℕ) :
    coeff n uncappedKernel = if n = 0 then -1 else 1 := coeff_mk _ _

@[simp] theorem coeff_ones (n : ℕ) : coeff n ones = 1 := coeff_mk _ _

@[simp] private theorem coeff_kernel_zero (M : ℕ) : coeff 0 (kernel M) = -1 := by
  simp [kernel]

private theorem coeff_kernel_succ (M n : ℕ) :
    coeff (n+1) (kernel M) = if n < M then 1 else 0 := by
  simp [kernel, coeff_X_pow, coeff_one, Finset.mem_range]

private theorem kernel_difference (M : ℕ) :
    uncappedKernel - kernel M = X^(M+1) * ones := by
  ext i
  cases i with
  | zero =>
      rw [map_sub, coeff_uncappedKernel, ite_eq_left rfl, coeff_kernel_zero, sub_self,
        coeff_X_pow_mul', ite_eq_right (by omega)]
  | succ n =>
      rw [map_sub, coeff_uncappedKernel, ite_eq_right (Nat.succ_ne_zero _), coeff_kernel_succ,
        coeff_X_pow_mul', coeff_ones]
      by_cases h : n < M
      · simp [h, show ¬ M+1 ≤ n+1 by omega]
      · simp [h, show M+1 ≤ n+1 by omega]

/-- Restoring the cap subtracts the contribution of the parts greater than it. -/
theorem uncapped_correction (M : ℕ) (H Y : Word) (hH : Bounded M H) (hY : Bounded M Y) :
    hostSeries (H ++ M :: Y) =
      uncappedCentre H Y - X^(M+1) * (ones * hostSeries H * hostSeries Y) := by
  rw [maximum_split M H Y hH hY]
  calc
    _ = uncappedCentre H Y - (uncappedKernel - kernel M) * hostSeries H * hostSeries Y := by
      unfold uncappedCentre gain
      ring
    _ = _ := by rw [kernel_difference]; ring

theorem uncapped_eq_rank (M : ℕ) (H Y : Word) (hH : Bounded M H) (hY : Bounded M Y)
    {i : ℕ} (hi : i ≤ M) :
    coeff i (uncappedCentre H Y) = profile (some (H ++ M :: Y)) i := by
  rw [← coeff_hostSeries, uncapped_correction M H Y hH hY, map_sub, coeff_X_pow_mul',
    ite_eq_right (by omega : ¬ M+1 ≤ i), sub_zero]

theorem uncapped_first_correction (M : ℕ) (H Y : Word)
    (hH : Bounded M H) (hY : Bounded M Y) :
    profile (some (H ++ M :: Y)) (M+1) = coeff (M+1) (uncappedCentre H Y) - 1 := by
  rw [← coeff_hostSeries, uncapped_correction M H Y hH hY, map_sub]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  simp [coeff_mul_range]

private theorem part_le_sum {a : ℕ} {X : Word} (h : a ∈ X) : a ≤ X.sum := by
  induction X with
  | nil => simp at h
  | cons b X ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega

theorem uncapped_pos (H Y : Word) (i : ℕ) : 0 < coeff i (uncappedCentre H Y) := by
  let M := H.sum + Y.sum + i
  have hH : Bounded M H := fun a ha =>
    (part_le_sum ha).trans (by dsimp [M]; omega)
  have hY : Bounded M Y := fun a ha =>
    (part_le_sum ha).trans (by dsimp [M]; omega)
  rw [uncapped_eq_rank M H Y hH hY (by dsimp [M]; omega), profile_pos_iff]
  simp only [List.sum_append, List.sum_cons]
  dsimp [M]
  omega

/-- A word fits the centre with no cap if it fits with some finite cap. -/
def FitsUncapped (U H Y : Word) : Prop := ∃ a : ℕ, Fits U (H ++ a :: Y)

private theorem fits_change_cap {U H Y : Word} {a M : ℕ}
    (hf : Fits U (H ++ a :: Y)) (hn : U.sum ≤ M) : Fits U (H ++ M :: Y) := by
  induction H generalizing U with
  | nil =>
      simp only [List.nil_append] at hf ⊢
      cases hf with
      | nil => exact .nil _
      | skip _ hf => exact .skip M hf
      | take hd _ hf =>
          simp only [List.sum_cons] at hn
          exact .take hd (by omega) hf
  | cons b H ih =>
      simp only [List.cons_append] at hf ⊢
      cases hf with
      | nil => exact .nil _
      | skip _ hf => exact .skip b (ih hf hn)
      | take hd hb hf =>
          simp only [List.sum_cons] at hn
          exact .take hd hb (ih hf (by omega))

/-- Exact-weight output words when the middle position has no cap. -/
def uncappedWords (H Y : Word) (n : ℕ) : Finset Word :=
  wordsOfWeight (H ++ (H.sum + Y.sum + n) :: Y) n

theorem mem_uncappedWords {H Y U : Word} {n : ℕ} :
    U ∈ uncappedWords H Y n ↔ FitsUncapped U H Y ∧ U.sum = n := by
  rw [uncappedWords, mem_wordsOfWeight]
  exact ⟨fun ⟨hf, hs⟩ => ⟨⟨_, hf⟩, hs⟩,
    fun ⟨⟨a, hf⟩, hs⟩ => ⟨fits_change_cap hf (by omega), hs⟩⟩

/-- The uncapped series counts each distinct output once, by weight. -/
theorem uncapped_coeff_eq_card (H Y : Word) (n : ℕ) :
    coeff n (uncappedCentre H Y) = (uncappedWords H Y n).card := by
  let M := H.sum + Y.sum + n
  have hH : Bounded M H := fun a ha => (part_le_sum ha).trans (by dsimp [M]; omega)
  have hY : Bounded M Y := fun a ha => (part_le_sum ha).trans (by dsimp [M]; omega)
  rw [uncapped_eq_rank M H Y hH hY (by dsimp [M]; omega), profile_eq_card]
  rfl

/-- The exact cumulative rank count viewed in the reals. -/
noncomputable def realCum (H : Word) (n : ℕ) : ℝ := (cum (some H) n : ℝ)

/-- Cumulative ratio into rank n + 1 viewed in the reals. -/
noncomputable def realRatio (H : Word) (n : ℕ) : ℝ := (ratio H n : ℝ)

theorem realCum_nonneg (H : Word) (n : ℕ) : 0 ≤ realCum H n :=
  Rat.cast_nonneg.mpr (cum_nonneg _ _)

theorem realCum_pos (H : Word) (n : ℕ) : 0 < realCum H n :=
  Rat.cast_pos.mpr (cum_pos _ _)

@[simp] theorem realCum_zero (H : Word) : realCum H 0 = 1 := by simp [realCum]

theorem realCum_succ (H : Word) (n : ℕ) :
    realCum H (n+1) = realCum H n + profile (some H) (n+1) := by
  simp [realCum, profile, rank]

theorem realRatio_mul (H : Word) (n : ℕ) :
    realRatio H n * realCum H n = realCum H (n+1) := by
  unfold realRatio realCum
  exact_mod_cast ratio_mul_cum H n

theorem realRatio_anti (H : Word) : Antitone (realRatio H) :=
  fun _ _ h => Rat.cast_le.mpr ((ratio_comparison H).1 h)

theorem realRatio_prefix {H Y : Word} (h : H <+: Y) (n : ℕ) :
    realRatio H n ≤ realRatio Y n :=
  Rat.cast_le.mpr (ratio_prefix h n)

theorem realRatio_ge_one (H : Word) (n : ℕ) : 1 ≤ realRatio H n := by
  unfold realRatio
  exact_mod_cast (ratio_mem_Icc H n).1

theorem realRatio_le_two (H : Word) (n : ℕ) : realRatio H n ≤ 2 := by
  unfold realRatio
  exact_mod_cast (ratio_mem_Icc H n).2

theorem realRatio_zero (H : Word) (h : 0 < H.sum) : realRatio H 0 = 2 := by
  have hh := realRatio_mul H 0
  rw [realCum_zero, mul_one, realCum_succ, realCum_zero, profile_one h] at hh
  linarith

theorem sum_profile (H : Word) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), profile (some H) i) = realCum H n := by
  induction n with
  | zero => simp
  | succ n => rw [Finset.sum_range_succ, realCum_succ, ← ‹_ = realCum H n›]

private theorem coeff_uncappedGain_zero (H : Word) : coeff 0 (uncappedGain H) = 0 := by
  rw [uncappedGain, map_add, coeff_zero_one, coeff_mul_range]
  simp only [zero_add, Finset.sum_range_one, Nat.zero_sub, coeff_uncappedKernel, ite_true,
    coeff_hostSeries, profile_zero, mul_one, add_neg_cancel]

private theorem coeff_uncappedGain_succ (H : Word) (n : ℕ) :
    coeff (n+1) (uncappedGain H) = (2-realRatio H n) * realCum H n := by
  rw [uncappedGain, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero _), zero_add, mul_comm,
    coeff_mul_range, Finset.sum_range_succ, sub_mul, realRatio_mul]
  have hd : (∑ i ∈ Finset.range (n+1), coeff i (hostSeries H) *
      coeff (n+1-i) uncappedKernel) = realCum H n := by
    rw [← sum_profile]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [ite_eq_right (by omega : n+1-i ≠ 0)]
  rw [hd, coeff_hostSeries, Nat.sub_self, coeff_uncappedKernel, ite_eq_left rfl, realCum_succ]
  ring

private theorem sum_tilt_eq (H : Word) (t : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+2), coeff i (tiltFactor t * hostSeries H)) =
      (realRatio H n-t) * realCum H n := by
  rw [show n+2 = (n+1)+1 by omega, Finset.sum_range_succ', sub_mul, realRatio_mul]
  simp only [coeff_tilt_zero, coeff_tilt_succ, coeff_hostSeries,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_profile]
  rw [sub_add_eq_add_sub]
  rw [← Finset.sum_range_succ' (f := fun i => profile (some H) i)]
  rw [sum_profile]

private theorem uncappedGain_tilt_nonneg (H : Word) (t : ℝ) (u : ℕ)
    (h : t ≤ realRatio H u) (i : ℕ) (hi : i ≤ u+1) :
    0 ≤ coeff i (tiltFactor t * uncappedGain H) := by
  cases i with
  | zero => simp [coeff_uncappedGain_zero]
  | succ i =>
      cases i with
      | zero =>
          simp only [coeff_tilt_succ, coeff_uncappedGain_succ, coeff_uncappedGain_zero,
            mul_zero, sub_zero, realCum_zero, mul_one]
          exact sub_nonneg.mpr (realRatio_le_two H 0)
      | succ i =>
          rw [coeff_tilt_succ, coeff_uncappedGain_succ, coeff_uncappedGain_succ]
          apply sub_nonneg.mpr
          have hti : t ≤ realRatio H i := h.trans (realRatio_anti H (by omega))
          have hprod : t * realCum H i ≤ realCum H (i+1) := by
            rw [← realRatio_mul]
            exact mul_le_mul_of_nonneg_right hti (realCum_nonneg H i)
          calc
            _ = (2-realRatio H i) * (t * realCum H i) := by ring
            _ ≤ (2-realRatio H i) * realCum H (i+1) :=
              mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr (realRatio_le_two H i))
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (sub_le_sub_left (realRatio_anti H (Nat.le_succ i)) _) (realCum_nonneg H (i+1))

private theorem tilt_tail_nonpos (H : Word) (t : ℝ) (u : ℕ)
    (h : realRatio H (u+1) ≤ t) (i : ℕ) (hi : u+1 < i) :
    coeff i (tiltFactor t * hostSeries H) ≤ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  rw [show j+2 = (j+1)+1 by omega, coeff_tilt_succ, coeff_hostSeries, coeff_hostSeries]
  have hbound : profile (some H) (j+2) ≤ realRatio H (j+1) * profile (some H) (j+1) := by
    unfold profile realRatio
    exact_mod_cast rank_le_ratio_mul H j
  exact sub_nonpos.mpr <| hbound.trans <|
    mul_le_mul_of_nonneg_right ((realRatio_anti H (by omega)).trans h) (profile_nonneg H _)

private theorem merge_cuts (a b : ℕ → ℝ) (ha : Antitone a) (hb : Antitone b)
    (hzero : a 0 = b 0) (k : ℕ) :
    ∃ u v : ℕ, u+v = k ∧ max (a (u+1)) (b (v+1)) ≤ min (a u) (b v) := by
  induction k with
  | zero =>
      refine ⟨0, 0, rfl, ?_⟩
      rw [← hzero, min_self, max_le_iff]
      exact ⟨ha (Nat.zero_le _), hzero ▸ hb (Nat.zero_le _)⟩
  | succ k ih =>
      obtain ⟨u, v, rfl, h⟩ := ih
      have hu := (le_max_left (a (u+1)) (b (v+1))).trans (h.trans (min_le_right _ _))
      have hv := (le_max_right (a (u+1)) (b (v+1))).trans (h.trans (min_le_left _ _))
      by_cases hnext : b (v+1) ≤ a (u+1)
      · exact ⟨u+1, v, by omega, max_le
          (le_min (ha (Nat.le_succ _)) ((ha (Nat.le_succ _)).trans hu))
          (le_min hnext (hb (Nat.le_succ _)))⟩
      · exact ⟨u, v+1, by omega, max_le
          (le_min (ha (Nat.le_succ _)) (le_of_not_ge hnext))
          (le_min ((hb (Nat.le_succ _)).trans hv) (hb (Nat.le_succ _)))⟩

theorem uncapped_centre_symm (H Y : Word) : uncappedCentre H Y = uncappedCentre Y H := by
  unfold uncappedCentre
  ring

private theorem coeff_uncapped_empty (Y : Word) (n : ℕ) :
    coeff (n+1) (uncappedCentre [] Y) = realCum Y n := by
  rw [show uncappedCentre [] Y = uncappedGain Y + hostSeries Y by
    simp only [uncappedCentre, uncappedGain, hostSeries_empty, mul_one]
    ring]
  rw [map_add, coeff_uncappedGain_succ, coeff_hostSeries, sub_mul, realRatio_mul, realCum_succ]
  ring

private theorem uncapped_logConcave_of_cuts (H Y : Word) (u v : ℕ)
    (hleft : realRatio Y v ≤ realRatio H u)
    (hnext : realRatio H (u+1) ≤ realRatio Y v) :
    coeff (u+v+1) (uncappedCentre H Y) * coeff (u+v+3) (uncappedCentre H Y) ≤
      coeff (u+v+2) (uncappedCentre H Y)^2 := by
  let t := realRatio Y v
  let D := tiltFactor t
  let A := D * hostSeries H
  let B := D * hostSeries Y
  let G := uncappedCentre H Y
  have hg (Z : Word) : D + uncappedKernel * (D * hostSeries Z) = D * uncappedGain Z := by
    unfold uncappedGain
    ring
  have hga (i : ℕ) (hi : i ≤ u+1) : 0 ≤ coeff i (D + uncappedKernel * A) := by
    rw [show A = D * hostSeries H by rfl, hg H]
    exact uncappedGain_tilt_nonneg H t u hleft i hi
  have hgb (i : ℕ) (hi : i ≤ v+1) : 0 ≤ coeff i (D + uncappedKernel * B) := by
    rw [show B = D * hostSeries Y by rfl, hg Y]
    exact uncappedGain_tilt_nonneg Y t v le_rfl i hi
  have hzero : (∑ j ∈ Finset.range (v+1+1), coeff j B) = 0 := by
    change (∑ j ∈ Finset.range (v+2), coeff j (tiltFactor t * hostSeries Y)) = 0
    rw [sum_tilt_eq, show t = realRatio Y v by rfl, sub_self, zero_mul]
  have h := centre_rectangle uncappedKernel A B t (u+1) (v+1) (by omega) (by omega)
    (fun n hn => by simp [Nat.ne_of_gt hn]) (tilt_tail_nonpos H t u hnext)
    (tilt_tail_nonpos Y t v (realRatio_anti Y (Nat.le_succ v))) hga hgb hzero
  have hring : D*A + D*B + uncappedKernel*A*B = D*(D*G) := by
    dsimp [A, B, G, uncappedCentre]
    ring
  change coeff (u+1+(v+1)+1) (D*A + D*B + uncappedKernel*A*B) ≤ 0 at h
  rw [hring, show u+1+(v+1)+1 = (u+v+2)+1 by omega] at h
  change coeff (u+v+2+1) (tiltFactor t * (tiltFactor t * G)) ≤ 0 at h
  simp only [coeff_tilt_succ] at h
  have hmul := mul_nonpos_of_nonpos_of_nonneg h (uncapped_pos H Y (u+v+1)).le
  change coeff (u+v+1) G * coeff (u+v+3) G ≤ coeff (u+v+2) G^2
  nlinarith only [hmul, sq_nonneg (coeff (u+v+2) G - t * coeff (u+v+1) G)]

/-- Uncapped ordinary coefficients are log-concave at every middle rank at least two. -/
theorem uncapped_logConcave (H Y : Word) (n : ℕ) :
    coeff (n+1) (uncappedCentre H Y) * coeff (n+3) (uncappedCentre H Y) ≤
      coeff (n+2) (uncappedCentre H Y)^2 := by
  have hempty (Z : Word) :
      coeff (n+1) (uncappedCentre [] Z) * coeff (n+3) (uncappedCentre [] Z) ≤
        coeff (n+2) (uncappedCentre [] Z)^2 := by
    simp only [coeff_uncapped_empty, pow_two]
    have h := realRatio_anti Z (Nat.le_succ n)
    change ((ratio Z (n+1) : ℚ) : ℝ) ≤ ((ratio Z n : ℚ) : ℝ) at h
    simp only [ratio, Rat.cast_div] at h
    simpa only [realCum, mul_comm, Nat.add_assoc] using
      (div_le_div_iff₀ (realCum_pos Z (n+1)) (realCum_pos Z n)).mp h
  have hne (Z : Word) (hz : Z.sum = 0) : hostSeries Z = hostSeries [] := by
    ext i
    cases i with
    | zero => simp
    | succ i =>
        simp only [coeff_hostSeries]
        rw [(profile_eq_zero_iff Z _).mpr (by omega),
          (profile_eq_zero_iff [] _).mpr (by simp)]
  by_cases hh : H.sum = 0
  · simpa only [uncappedCentre, hne H hh] using hempty Y
  by_cases hy : Y.sum = 0
  · rw [uncapped_centre_symm]
    simpa only [uncappedCentre, hne Y hy] using hempty H
  obtain ⟨u, v, rfl, hm⟩ := merge_cuts (realRatio H) (realRatio Y)
    (realRatio_anti H) (realRatio_anti Y)
    ((realRatio_zero H (by omega)).trans (realRatio_zero Y (by omega)).symm) n
  by_cases hr : realRatio Y v ≤ realRatio H u
  · exact uncapped_logConcave_of_cuts H Y u v hr
      ((le_max_left _ _).trans (hm.trans (min_le_right _ _)))
  · rw [uncapped_centre_symm, add_comm u v]
    exact uncapped_logConcave_of_cuts Y H v u (le_of_not_ge hr)
      ((le_max_right _ _).trans (hm.trans (min_le_left _ _)))

theorem uncapped_ratio_step (H Y : Word) (n : ℕ) :
    let g i := coeff i (uncappedCentre H Y)
    g (n+3) / g (n+2) ≤ g (n+2) / g (n+1) := by
  apply (div_le_div_iff₀ (uncapped_pos H Y (n+2)) (uncapped_pos H Y (n+1))).mpr
  simpa only [mul_comm, pow_two] using uncapped_logConcave H Y n

private theorem host_product_zero_above (H Y : Word) (n : ℕ) (hn : H.sum + Y.sum < n) :
    coeff n (hostSeries H * hostSeries Y) = 0 := by
  rw [coeff_mul_range]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [coeff_hostSeries]
  by_cases h : H.sum < i
  · rw [(profile_eq_zero_iff H i).mpr h, zero_mul]
  · rw [(profile_eq_zero_iff Y (n-i)).mpr (by omega), mul_zero]

private theorem uncapped_eventual (H Y : Word) {n : ℕ} (hn : H.sum + Y.sum < n) :
    coeff n (uncappedCentre H Y) =
      ∑ i ∈ Finset.range (H.sum + Y.sum + 1), coeff i (hostSeries H * hostSeries Y) := by
  rw [uncappedCentre, map_add, map_add, coeff_hostSeries, coeff_hostSeries,
    (profile_eq_zero_iff H n).mpr (by omega), (profile_eq_zero_iff Y n).mpr (by omega),
    zero_add, zero_add, mul_assoc, mul_comm uncappedKernel, coeff_mul_range]
  rw [← Finset.sum_subset (Finset.range_mono (by omega :
    H.sum + Y.sum + 1 ≤ n+1)) (fun i hi hnot => ?_)]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [ite_eq_right (by omega : n-i ≠ 0)]
  · rw [Finset.mem_range] at hnot
    rw [host_product_zero_above H Y i (by omega), zero_mul]

/-- The uncapped coefficients never decrease. -/
theorem uncapped_monotone (H Y : Word) : Monotone fun n => coeff n (uncappedCentre H Y) := by
  apply monotone_nat_of_le_succ
  intro i
  by_contra! h
  cases i with
  | zero =>
      change coeff 1 (uncappedCentre H Y) < coeff 0 (uncappedCentre H Y) at h
      have hz : coeff 0 (uncappedCentre H Y) = 1 := by
        rw [uncappedCentre, map_add, map_add, coeff_mul_range]
        simp [coeff_mul_range]
      rw [hz] at h
      simp [uncappedCentre, coeff_mul_range, Finset.sum_range_succ] at h
  | succ i =>
      let g (j : ℕ) := coeff j (uncappedCentre H Y)
      have hr : Antitone (fun n => g (n+2) / g (n+1)) :=
        antitone_nat_of_succ_le (fun n => uncapped_ratio_step H Y n)
      let n := i + H.sum + Y.sum
      have heq : g (n+2) = g (n+1) :=
        (uncapped_eventual H Y (by dsimp [n]; omega)).trans
          (uncapped_eventual H Y (by dsimp [n]; omega)).symm
      have htail := hr (show i ≤ n by dsimp [n]; omega)
      change g (n+2) / g (n+1) ≤ g (i+2) / g (i+1) at htail
      rw [heq, div_self (uncapped_pos H Y _).ne'] at htail
      exact (not_le_of_gt ((div_lt_one (uncapped_pos H Y _)).mpr h)) htail

/-- The finite central counts rise weakly through degree M. Successive ratios are
    nonincreasing from the ratio into degree two through that into M+1. -/
theorem finite_centre_ratios (M : ℕ) (H Y : Word) (hH : Bounded M H) (hY : Bounded M Y) :
    let f := profile (some (H ++ M :: Y))
    (∀ i, 1 ≤ i → i ≤ M → 1 ≤ f i / f (i-1)) ∧
      (∀ i, 2 ≤ i → i ≤ M → f (i+1) / f i ≤ f i / f (i-1)) := by
  let f := profile (some (H ++ M :: Y))
  let g (i : ℕ) := coeff i (uncappedCentre H Y)
  have hfm (i : ℕ) (hi : i ≤ M) : g i = f i := uncapped_eq_rank M H Y hH hY hi
  have hp (i : ℕ) (hi : i ≤ M) : 0 < f i := hfm i hi ▸ uncapped_pos H Y i
  constructor
  · intro i hlo hi
    apply (le_div_iff₀ (hp (i-1) (by omega))).mpr
    rw [one_mul]
    change f (i-1) ≤ f i
    rw [← hfm i hi, ← hfm (i-1) (by omega)]
    exact uncapped_monotone H Y (by omega)
  · intro i hlo hi
    have hbound : f (i+1) ≤ g (i+1) := by
      by_cases hnext : i+1 ≤ M
      · exact (hfm (i+1) hnext).symm.le
      · have heq : i = M := by omega
        subst i
        exact (uncapped_first_correction M H Y hH hY).le.trans (by linarith)
    change f (i+1) / f i ≤ f i / f (i-1)
    refine (div_le_div_of_nonneg_right hbound (hp i hi).le).trans ?_
    rw [← hfm i hi, ← hfm (i-1) (by omega)]
    simpa only [show i-2+1 = i-1 by omega, show i-2+3 = i+1 by omega,
      show i-2+2 = i by omega] using uncapped_ratio_step H Y (i-2)

end Vatter
