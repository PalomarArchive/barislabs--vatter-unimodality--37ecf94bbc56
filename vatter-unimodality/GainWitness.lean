module

public import GainWitnessSigns

/-! Constructing the finite-sum witness from the actual ordinary rate. -/

@[expose] public section


namespace Vatter

open Set VatterSigns VatterGain VatterExpansion

private theorem sum_revB {j d : ℕ} (hd : d ≤ j) (l : ℝ) (Y : Word) :
    (∑ s ∈ Finset.range d, revB j l Y s) =
      ∑ s ∈ Finset.range d, (profile (some Y) (j - s) - l * profile (some Y) (j - s - 1)) := by
  apply Finset.sum_congr rfl
  intro s hs
  have h := Finset.mem_range.mp hs
  rw [revB_eq_profile l Y (by omega), show j - (s + 1) = j - s - 1 by omega]

private theorem maximizing_window_front {M j d : ℕ} (hj : M < j) (hd₁ : 1 ≤ d) (hdM : d ≤ M)
    {Y : Word} (h : witnessWindowRatio Y j d = witnessRate M Y j)
    (hden : 0 < witnessWindowSum Y (j - 1) d) :
    0 < profile (some Y) (j - d) ∧
      witnessRate M Y j * profile (some Y) (j - d) ≤ profile (some Y) (j - d + 1) := by
  constructor
  · by_contra! hn
    have hzero := le_antisymm hn (profile_nonneg Y _)
    have hw := (profile_eq_zero_iff Y _).mp hzero
    have hs : witnessWindowSum Y (j - 1) d = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hsd := Finset.mem_range.mp hs
      exact (profile_eq_zero_iff Y _).mpr (by omega)
    exact hden.not_ge hs.le
  · have h₀ := witnessWindow_tilt_eq_zero h hden
    have h₁ := witnessWindow_tilt_nonpos (Y := Y) hj (show d - 1 ≤ M by omega)
    nth_rw 1 [show d = (d - 1) + 1 by omega] at h₀
    rw [Finset.sum_range_succ, show j - (d - 1) = j - d + 1 by omega,
      Nat.add_sub_cancel] at h₀
    linarith only [h₀, h₁]

private theorem actual_reverse_sign {M g i r : ℕ} (hM : 3 ≤ M)
    (hg : 2 ≤ g ∨ g = 1 ∧ 6 ≤ M) (hi : i ≤ M) (hir : M + g - i ≤ r - 1)
    {Y : Word} (hYp : PositiveHost Y) (hY : Bounded M Y) (hYn : 0 < Y.sum)
    {p : GainParameters} (hDom : Domain (M == 3) p) (hl : 1 < 1 + p.c)
    (hlc : 1 + p.c ≤ auxiliaryCutoff M)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, SmoothedOrder u (pathRate u) (pathCorrection M u) (some Y))
    (hden : 0 < profile (some Y) (r - 1))
    (hraw : (1 + p.c) * profile (some Y) (r - 1) ≤ profile (some Y) r) :
    0 ≤ revA M (M + g) p.z (1 + p.c) Y i := by
  have hg₁ : 1 ≤ g := by rcases hg with h | h <;> omega
  rw [revA_eq_filteredCoeff _ _ _ (by omega)]
  have hz : p.z ∈ Icc (0 : ℝ) 1 := ⟨hDom.z_nonneg, hDom.z_le_one⟩
  have hbranch : 1 + p.c = pathRate p.z ∨ p.z = 1 := by
    obtain h | h := hDom.branch
    · exact Or.inl (by rw [h, pathRate])
    · exact Or.inr h.1
  by_cases hk : 2 ≤ M + g - i
  · exact gain_filtered_nonneg_of_witness hM hk hir hYp hY hz hl hlc hbranch hG hden hraw
  · have he : M + g - i = 1 := by omega
    have hlarge : 6 ≤ M := by rcases hg with h | h <;> omega
    rw [he]
    exact gain_rankOne_nonneg hlarge hYn hz hl hlc hbranch

/-- The actual unweighted witness supplies exactly the alternatives used by the gain band. -/
theorem actual_gain_witness {M g : ℕ} {Y : Word} {p : GainParameters} {solo : Bool}
    (hDom : Domain (M == 3) p) (hM : 3 ≤ M) (hg : 2 ≤ g ∨ g = 1 ∧ 6 ≤ M)
    (hYp : PositiveHost Y) (hY : Bounded M Y) (hYn : 0 < Y.sum)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, SmoothedOrder u (pathRate u) (pathCorrection M u) (some Y))
    (hlEq : 1 + p.c = witnessRate M Y (M + g)) (hRate : pathRate p.b < 1 + p.c)
    (hlc : 1 + p.c ≤ auxiliaryCutoff M)
    (hSingle : solo = true → pathCoeff M p.b (some Y) (M + g) ≤ 0) :
    Witness solo M (revA M (M + g) p.z (1 + p.c) Y) (revB (M + g) (1 + p.c) Y) := by
  let j := M + g
  let l := 1 + p.c
  have hg₁ : 1 ≤ g := by rcases hg with h | h <;> omega
  have hj : M < j := by dsimp [j]; omega
  have ht : 1 ≤ pathRate p.b := by
    simpa only [pathRate_zero] using (pathRate_mono (u := 0) le_rfl hDom.b_nonneg)
  have hl : 1 < l := ht.trans_lt hRate
  have hlEq' : l = witnessRate M Y j := hlEq
  obtain ⟨r, hr, _, hden, hratio⟩ | ⟨d, hd₁, hdM, hden, hratio⟩ :=
    witnessRate_attains (hlEq' ▸ zero_lt_one.trans hl)
  · have hraw : l * profile (some Y) (r - 1) ≤ profile (some Y) r :=
      (le_div_iff₀ hden).mp (hlEq'.trans hratio.symm).le
    have hsolo : solo = false := by
      cases solo with
      | false => rfl
      | true =>
          have hb : p.b ∈ Icc (0 : ℝ) 1 := ⟨hDom.b_nonneg, hDom.b_le_z.trans hDom.z_le_one⟩
          have hs := filteredCoeff_nonpos_after (hG p.b hb) (by omega : 2 ≤ j)
            (show j ≤ r - 1 by omega) (hSingle rfl)
          have hh := path_smoothedPost (by omega : 2 ≤ M) hG hb (r - 1) (by omega) hs
          rw [show r - 1 + 1 = r by omega] at hh
          exact False.elim (((mul_lt_mul_of_pos_right hRate hden).trans_le hraw).not_ge hh)
    left
    refine ⟨hsolo, ?_, fun i _ hi => actual_reverse_sign hM hg hi (by omega) hYp hY hYn
      hDom hl hlc hG hden hraw⟩
    rw [← Finset.sum_range_one (f := revB j l Y), sum_revB (by omega : 1 ≤ j), hlEq']
    exact witnessWindow_tilt_nonpos hj (by omega)
  · obtain ⟨hpos, hraw⟩ := maximizing_window_front hj hd₁ hdM hratio hden
    have hpos' : 0 < profile (some Y) (j - d + 1 - 1) := by simpa using hpos
    have hraw' : l * profile (some Y) (j - d + 1 - 1) ≤ profile (some Y) (j - d + 1) := by
      simpa only [hlEq', Nat.add_sub_cancel] using hraw
    right
    refine ⟨d, hd₁, hdM, ?_, ?_, fun i hdi hi =>
      actual_reverse_sign hM hg hi (r := j - d + 1) (by omega)
        hYp hY hYn hDom hl hlc hG hpos' hraw'⟩
    · intro w hw
      rw [sum_revB (by omega : w ≤ j), hlEq]
      exact witnessWindow_tilt_nonpos hj (hw.trans hdM)
    · rw [sum_revB (by omega : d ≤ j), hlEq]
      exact witnessWindow_tilt_eq_zero hratio hden

end Vatter
