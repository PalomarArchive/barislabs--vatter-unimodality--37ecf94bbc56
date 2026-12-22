module

public import AppliedGain
public import AuxiliaryScalar

/-! The auxiliary pole-one comparison on the initial range and one-rank boundary. -/

@[expose] public section


namespace Vatter

open PowerSeries

noncomputable section

def auxiliaryCutoff (M : ℕ) : ℝ := if M = 3 then 89 / 50 else 73 / 40

def auxiliaryCorrection (M : ℕ) : ℝ := 1 / ((M : ℝ) - 1)

def auxiliaryCoeff (M : ℕ) (l : ℝ) (W : Option Word) (i : ℕ) : ℝ :=
  filteredCoeff 1 l (auxiliaryCorrection M) W i

theorem auxiliaryCutoff_bounds (M : ℕ) : 1 < auxiliaryCutoff M ∧ auxiliaryCutoff M ≤ 73 / 40 := by
  unfold auxiliaryCutoff
  split <;> norm_num

theorem auxiliaryCorrection_nonneg {M : ℕ} (hM : 3 ≤ M) : 0 ≤ auxiliaryCorrection M := by
  have h : (3 : ℝ) ≤ M := by exact_mod_cast hM
  exact div_nonneg zero_le_one (by linarith)

private theorem auxiliaryCorrection_le {M d : ℕ} (hd : 0 < d) (h : d + 1 ≤ M) :
    auxiliaryCorrection M ≤ 1 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (d : ℝ) + 1 ≤ M := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0 < (M : ℝ) - 1) hd').mpr
  linarith only [h']

theorem auxiliaryCoeff_step (M : ℕ) (l : ℝ) (W : Option Word) {j : ℕ} (hj : 0 < j) :
    auxiliaryCoeff M l W (j + 1) - auxiliaryCoeff M l W j =
      profile W (j + 1) - l * profile W j := by
  unfold auxiliaryCoeff
  simpa only [one_mul, ite_eq_right hj.ne', add_zero] using
    filteredCoeff_succ_sub 1 l (auxiliaryCorrection M) W j

theorem auxiliaryCoeff_formula (M : ℕ) (l : ℝ) (T : Word) {i : ℕ} (hi : 0 < i) :
    auxiliaryCoeff M l (some T) i = profile (some T) i -
      (l - 1) * (realCum T (i - 1) + auxiliaryCorrection M) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  unfold auxiliaryCoeff
  rw [filteredCoeff_succ_sum, Nat.succ_sub_one, realCum_eq_sum]
  simp

theorem auxiliaryCoeff_two_pos {M : ℕ} (hM : 3 ≤ M) {l : ℝ} (hl : 1 < l)
    (hlc : l ≤ auxiliaryCutoff M) {T : Word} (hT : 0 < T.sum) (h₂ : profile (some T) 2 = 2) :
    0 < auxiliaryCoeff M l (some T) 2 := by
  rw [auxiliaryCoeff_formula _ _ _ (by decide), h₂]
  have hC : realCum T 1 = 2 := by rw [realCum_succ T 0, realCum_zero, profile_one hT]; norm_num
  rw [hC]
  by_cases hm : M = 3
  · subst M
    norm_num [auxiliaryCutoff] at hlc
    norm_num [auxiliaryCorrection]
    linarith
  · have hM4 : 4 ≤ M := by omega
    have hg : auxiliaryCorrection M ≤ 1 / 3 := auxiliaryCorrection_le (d := 3) (by decide) hM4
    have hstep := mul_le_mul_of_nonneg_left (add_le_add_left hg 2) (sub_nonneg.mpr hl.le)
    have hlmax := hlc.trans (auxiliaryCutoff_bounds M).2
    linarith only [hstep, hlmax]

theorem auxiliaryCoeff_one_pos {M : ℕ} (hM : 6 ≤ M) {l : ℝ} (hl : 1 < l)
    (hlc : l ≤ auxiliaryCutoff M) {T : Word} (hT : 0 < T.sum) :
    0 < auxiliaryCoeff M l (some T) 1 := by
  rw [auxiliaryCoeff_formula _ _ _ (by decide), profile_one hT]
  norm_num
  have hg : auxiliaryCorrection M ≤ 1 / 5 := auxiliaryCorrection_le (by decide : 0 < 5) hM
  have hstep := mul_le_mul_of_nonneg_left (add_le_add_left hg 1) (sub_nonneg.mpr hl.le)
  have hlmax := hlc.trans (auxiliaryCutoff_bounds M).2
  linarith only [hstep, hlmax]

/-- An interior or end split with two positions has both weight-two fitting lists. -/
theorem profile_two_of_max_split {m : ℕ} (hm : 2 ≤ m) {H Y : Word}
    (hH : Bounded m H) (hY : Bounded m Y) (hpH : PositiveHost H) (hpY : PositiveHost Y)
    (hne : H ≠ [] ∨ Y ≠ []) : profile (some (H ++ m :: Y)) 2 = 2 := by
  have hf : hostSeries (H ++ m :: Y) =
      hostSeries H + hostSeries Y + (kernel m * hostSeries H) * hostSeries Y := by
    rw [maximum_split m H Y hH hY, gain, add_mul, one_mul]
    ring
  rw [← coeff_hostSeries, hf]
  have hm1 : 1 < m := by omega
  have hm0 : 0 < m := by omega
  have he (T : Word) (hp : PositiveHost T) (hn : T ≠ []) := profile_one (hp.sum_pos hn)
  obtain h | h := hne.imp (he H hpH) (he Y hpY)
  all_goals
    simp [map_add, coeff_mul_range, Finset.sum_range_succ, coeff_kernel_succ, hm1, hm0, h]
    ring

/-- At indices at most the actual maximum, the auxiliary step follows from the centre ratios. -/
theorem auxiliary_decay_through_max {M m i : ℕ} (hM : 3 ≤ M) {l : ℝ} (hl : 1 < l)
    (hlc : l ≤ auxiliaryCutoff M) {H Y : Word} (hH : Bounded m H) (hY : Bounded m Y)
    (hi : 2 ≤ i) (him : i ≤ m) (h₂ : profile (some (H ++ m :: Y)) 2 = 2)
    (hn : auxiliaryCoeff M l (some (H ++ m :: Y)) i ≤ 0) :
    auxiliaryCoeff M l (some (H ++ m :: Y)) (i + 1) ≤
      auxiliaryCoeff M l (some (H ++ m :: Y)) i := by
  let T : Word := H ++ m :: Y
  let f := profile (some T)
  let A := auxiliaryCoeff M l (some T)
  have hT : 0 < T.sum := by simp [T]; omega
  have hA₂ : 0 < A 2 := auxiliaryCoeff_two_pos hM hl hlc hT h₂
  have hf (j : ℕ) (hj : j ≤ m) : 0 < f j :=
    (profile_pos_iff T j).mpr (by simp [T]; omega)
  change A (i + 1) ≤ A i
  change A i ≤ 0 at hn
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      by_cases he : i = 2
      · exact False.elim (hA₂.not_ge (he ▸ hn))
      · by_contra! hnext
        have hstep := auxiliaryCoeff_step M l (some T) (by omega : 0 < i)
        change A (i + 1) - A i = f (i + 1) - l * f i at hstep
        have hrat : l < f (i + 1) / f i := (lt_div_iff₀ (hf i him)).mpr
          (by linarith only [hnext, hstep])
        have hprev : l < f i / f (i - 1) := hrat.trans_le
          ((finite_centre_ratios m H Y hH hY).2 i hi him)
        have hraw := (lt_div_iff₀ (hf (i - 1) (by omega))).mp hprev
        have hstep' := auxiliaryCoeff_step M l (some T) (by omega : 0 < i - 1)
        rw [show i - 1 + 1 = i by omega] at hstep'
        change A i - A (i - 1) = f i - l * f (i - 1) at hstep'
        have hp : A (i - 1) ≤ 0 := by linarith only [hraw, hstep', hn]
        have hd := ih (i - 1) (by omega) (by omega) (by omega) hp
        rw [show i - 1 + 1 = i by omega] at hd
        linarith only [hraw, hstep', hd]

/-- At small rates a nonempty host has a nonnegative first auxiliary test. -/
theorem auxiliaryCoeff_one_nonneg {M : ℕ} (hM : 3 ≤ M) {l : ℝ}
    (hl : l ≤ 2 - 1 / (M : ℝ)) {T : Word} (hT : 0 < T.sum) :
    0 ≤ auxiliaryCoeff M l (some T) 1 := by
  have hm : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM₀ : (M : ℝ) ≠ 0 := by linarith
  have hM₁ : (M : ℝ) - 1 ≠ 0 := by linarith
  have he : (1 - 1 / (M : ℝ)) * (1 + auxiliaryCorrection M) = 1 := by
    unfold auxiliaryCorrection
    field_simp
    ring
  have hp := mul_le_mul_of_nonneg_right (sub_le_sub_right hl 1)
    (add_nonneg zero_le_one (auxiliaryCorrection_nonneg hM))
  rw [show (2 : ℝ) - 1 / M - 1 = 1 - 1 / M by ring, he] at hp
  rw [auxiliaryCoeff_formula _ _ _ (by decide), profile_one hT, Nat.sub_self, realCum_zero,
    sub_nonneg]
  exact hp

private theorem realCum_power_bound (T : Word) (n : ℕ) : realCum T n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← realRatio_mul, pow_succ, mul_comm (2^n)]
    exact mul_le_mul (realRatio_le_two T n) ih (realCum_nonneg T n) (by norm_num)

/-- Removing the cap gives the next ratio bound and the local determinant bound. -/
private theorem auxiliary_uncapped_bounds {H Y : Word} {m : ℕ} (hm : 2 ≤ m)
    (hH : Bounded m H) (hY : Bounded m Y) (h₂ : profile (some (H ++ m :: Y)) 2 = 2) :
    profile (some (H ++ m :: Y)) (m + 1) + 1 ≤ 2 * profile (some (H ++ m :: Y)) m ∧
    profile (some (H ++ m :: Y)) (m + 2) * profile (some (H ++ m :: Y)) m ≤
      (profile (some (H ++ m :: Y)) (m + 1) + 1)^2 := by
  let T := H ++ m :: Y
  let g := fun i => coeff i (uncappedCentre H Y)
  have hmD : g m = profile (some T) m := uncapped_eq_rank m H Y hH hY le_rfl
  have hB : g (m + 1) = profile (some T) (m + 1) + 1 := by
    exact (eq_sub_iff_add_eq.mp (uncapped_first_correction m H Y hH hY)).symm
  have hC : profile (some T) (m + 2) ≤ g (m + 2) := by
    -- Every fitting word still fits after removing the cap on this maximum.
    rw [profile_eq_card, show g (m + 2) = _ from uncapped_coeff_eq_card H Y _]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro U hu
    obtain ⟨hfit, hw⟩ := mem_wordsOfWeight.mp hu
    exact mem_uncappedWords.mpr ⟨⟨m, hfit⟩, hw⟩
  rw [← hmD, ← hB]
  constructor
  · have hanti : Antitone (fun n => g (n + 2) / g (n + 1)) :=
      antitone_nat_of_succ_le (uncapped_ratio_step H Y)
    have hr := hanti (show 0 ≤ m - 1 by omega)
    change g (m - 1 + 2) / g (m - 1 + 1) ≤ g 2 / g 1 at hr
    rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hr
    have hstart : g 2 / g 1 = 2 := by
      change coeff 2 (uncappedCentre H Y) / coeff 1 (uncappedCentre H Y) = _
      rw [uncapped_eq_rank m H Y hH hY hm, uncapped_eq_rank m H Y hH hY (by omega : 1 ≤ m),
        h₂, profile_one (by simp; omega), div_one]
    have hg : 0 < g m := uncapped_pos H Y m
    exact (div_le_iff₀ hg).mp (hr.trans_eq hstart)
  · have hlc := uncapped_logConcave H Y (m - 1)
    change g (m - 1 + 1) * g (m - 1 + 3) ≤ g (m - 1 + 2)^2 at hlc
    rw [show m - 1 + 1 = m by omega, show m - 1 + 3 = m + 2 by omega,
      show m - 1 + 2 = m + 1 by omega, mul_comm] at hlc
    exact (mul_le_mul_of_nonneg_right hC (uncapped_pos H Y m).le).trans hlc

/-- Clear the positive denominators before applying the integer comparison. -/
private theorem auxiliary_scalar_real {M m A B C D : ℕ} {l : ℝ}
    (hM : 3 ≤ M) (hm : m ≤ M) (hA : 4 ≤ A) (hAm : A ≤ 2^m)
    (hB : 1 ≤ B) (hBA : B ≤ A) (hC : A * C ≤ (A + B) * B)
    (hlc : l ≤ auxiliaryCutoff M) (hl : 2 - 1 / (M : ℝ) < l)
    (hn : (B : ℝ) ≤ (l - 1) * ((A : ℝ) + auxiliaryCorrection M))
    (hnext : l * (B : ℝ) < (C : ℝ)) (hBD : B + 1 ≤ 2 * D) (hDA : 2 * D ≤ A)
    (hCD : C * D ≤ (B + 1)^2) (hlo : 3 ≤ m → D + 4 ≤ A) (hhi : A ≤ D + 2^(m - 1)) :
    False := by
  have hM₅ : M ≤ 5 := by
    by_contra! h
    have hM₆ : (6 : ℝ) ≤ M := by exact_mod_cast h
    have hi : 1 / (M : ℝ) ≤ 1 / 6 :=
      (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    linarith only [hi, hl, hlc, (auxiliaryCutoff_bounds M).2]
  let q := M - 1
  let S := A * q + 1
  have hq : (q : ℝ) = (M : ℝ) - 1 := by
    change ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1
    rw [Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one]
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by dsimp [q]; omega)
  have hS : (S : ℝ) = ((A : ℝ) + auxiliaryCorrection M) * q := by
    simp only [S, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_mul]
    rw [auxiliaryCorrection, ← hq, div_mul_cancel₀ _ hqpos.ne']
  have hscaled := mul_le_mul_of_nonneg_right hn hqpos.le
  rw [mul_assoc, ← hS] at hscaled
  have hSpos : 0 < (S : ℝ) := by exact_mod_cast (show 0 < S by dsimp [S]; omega)
  have hB₀ : 0 ≤ (B : ℝ) := by positivity
  have hmpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hmul : (2 - 1 / (M : ℝ)) * B * M = (2 * (M : ℝ) - 1) * B := by
    field_simp
  apply auxiliary_scalar_int hM hM₅ hm hA hAm hB hBA hC ?_ ?_ ?_ hBD hDA hCD hlo hhi
  · change B * q * _ ≤ _ * S
    by_cases h3 : M = 3
    · simp only [h3, ite_true, auxiliaryCutoff] at hlc ⊢
      have hh : (B : ℝ) * q * 50 ≤ 39 * S := by
        nlinarith only [hscaled, mul_le_mul_of_nonneg_right hlc hSpos.le]
      exact_mod_cast hh
    · simp only [h3, ite_false, auxiliaryCutoff] at hlc ⊢
      have hh : (B : ℝ) * q * 40 ≤ 33 * S := by
        nlinarith only [hscaled, mul_le_mul_of_nonneg_right hlc hSpos.le]
      exact_mod_cast hh
  · have hh := mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_right hl.le hB₀).trans_lt hnext) hmpos
    rw [hmul, mul_comm (C : ℝ)] at hh
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast [Nat.cast_sub (show 1 ≤ 2 * M by omega)]
    exact hh
  · change (S + B * q) * B < S * C
    have hh : ((S : ℝ) + B * q) * B < S * C := by
      have h₁ := mul_le_mul_of_nonneg_right hscaled hB₀
      have h₂ := mul_lt_mul_of_pos_left hnext hSpos
      linarith only [h₁, h₂]
    exact_mod_cast hh

/-- The only extra local comparison, from the uncapped centre and a scalar bound. -/
theorem auxiliary_decay_after_max {M m : ℕ} (hM : 3 ≤ M) (hm : 2 ≤ m)
    (hmM : m ≤ M) {l : ℝ} (hlc : l ≤ auxiliaryCutoff M)
    (hl : 2 - 1 / (M : ℝ) < l) {H Y : Word} (hH : Bounded m H) (hY : Bounded m Y)
    (h₂ : profile (some (H ++ m :: Y)) 2 = 2)
    (hn : auxiliaryCoeff M l (some (H ++ m :: Y)) (m + 1) ≤ 0) :
    auxiliaryCoeff M l (some (H ++ m :: Y)) (m + 2) ≤
      auxiliaryCoeff M l (some (H ++ m :: Y)) (m + 1) := by
  let T := H ++ m :: Y
  let A := (wordsAtMost T m).card
  let B := (wordsOfWeight T (m + 1)).card
  let C := (wordsOfWeight T (m + 2)).card
  let D := (wordsOfWeight T m).card
  have hA : realCum T m = (A : ℝ) := by simp [realCum, cum, columnWords, A]
  have hB : profile (some T) (m + 1) = (B : ℝ) := profile_eq_card T _
  have hC : profile (some T) (m + 2) = (C : ℝ) := profile_eq_card T _
  have hD : profile (some T) m = (D : ℝ) := profile_eq_card T _
  have hsum : (A : ℝ) = realCum T (m - 1) + (D : ℝ) := by
    have he := realCum_succ T (m - 1)
    rwa [show m - 1 + 1 = m by omega, hA, hD] at he
  have hT₁ : 0 < T.sum := by simp [T]; omega
  have hC₂ : realCum T 2 = 4 := by
    show realCum T (1 + 1) = _
    rw [realCum_succ T 1, realCum_succ T 0, realCum_zero, profile_one hT₁, h₂]
    norm_num
  have hmono : Monotone (realCum T) := fun _ _ h => Rat.cast_le.mpr (cum_rank_mono (some T) h)
  have hDupper : 2 * (D : ℝ) ≤ A := by
    have hh := mul_le_mul_of_nonneg_right (realRatio_le_two T (m - 1))
      (realCum_nonneg T (m - 1))
    rw [realRatio_mul, show m - 1 + 1 = m by omega, hA] at hh
    linarith only [hsum, hh]
  have hCupper : (A : ℝ) * C ≤ (A + B : ℝ) * B := by
    have hh := profile_le_cumulativeRatio (i := m + 2) (by omega) T
    rw [show m + 2 - 1 = m + 1 by omega] at hh
    have hr := hh.trans (mul_le_mul_of_nonneg_right (realRatio_anti T (Nat.le_succ m))
      (profile_nonneg T (m + 1)))
    have hp := mul_le_mul_of_nonneg_left hr (realCum_nonneg T m)
    rw [hB, hC, ← mul_assoc, mul_comm (realCum T m) (realRatio T m), realRatio_mul,
      realCum_succ, hA, hB] at hp
    exact hp
  obtain ⟨hBD, hCD⟩ := auxiliary_uncapped_bounds hm hH hY h₂
  rw [hB, hD] at hBD
  rw [hC, hD, hB] at hCD
  have hstep := auxiliaryCoeff_step M l (some T) (by omega : 0 < m + 1)
  change auxiliaryCoeff M l (some T) (m + 1) ≤ 0 at hn
  rw [auxiliaryCoeff_formula _ _ _ (by omega), Nat.add_sub_cancel, hA, hB, sub_nonpos] at hn
  by_contra! hf
  have hnext : l * (B : ℝ) < (C : ℝ) := by
    rw [hB, hC] at hstep
    linarith only [hstep, hf]
  have hBpos : 1 ≤ B := by
    by_contra! hh
    have hzero : profile (some T) (m + 1) = 0 := by rw [hB, show B = 0 by omega, Nat.cast_zero]
    have hweight := (profile_eq_zero_iff T _).mp hzero
    have hzero' := (profile_eq_zero_iff T (m + 2)).mpr (by omega)
    rw [← hB, ← hC, hzero, hzero', mul_zero] at hnext
    exact (lt_irrefl 0) hnext
  refine auxiliary_scalar_real (D := D) hM hmM ?_ ?_ hBpos ?_ ?_ hlc hl hn hnext ?_ ?_ ?_ ?_ ?_
  · have h := hmono hm
    rw [hC₂, hA] at h
    exact_mod_cast h
  · have h := realCum_power_bound T m
    rw [hA] at h
    exact_mod_cast h
  · have : (B : ℝ) ≤ A := by linarith only [hBD, hDupper]
    exact_mod_cast this
  · exact_mod_cast hCupper
  · exact_mod_cast hBD
  · exact_mod_cast hDupper
  · exact_mod_cast hCD
  · intro hm₃
    have h := hmono (show 2 ≤ m - 1 by omega)
    rw [hC₂] at h
    have : (D : ℝ) + 4 ≤ A := by linarith only [hsum, h]
    exact_mod_cast this
  · have h := realCum_power_bound T (m - 1)
    have : (A : ℝ) ≤ (D : ℝ) + 2^(m - 1) := by linarith only [hsum, h]
    exact_mod_cast this

end

end Vatter

