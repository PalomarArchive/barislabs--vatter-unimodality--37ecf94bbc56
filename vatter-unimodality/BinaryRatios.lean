module

public import BinaryWindows

/-!
# Binary ordinary ratio comparisons

The local gain and slope inequalities below are used at the two cuts
of the shortest-gap proof.
-/

@[expose] public section


namespace Vatter

open PowerSeries

/-- Ratio into ordinary rank i, with zero when the preceding count is zero. -/
noncomputable def binaryRatio (H : Word) (i : ℕ) : ℝ :=
  profile (some H) i / profile (some H) (i-1)

/-- Consecutive ordinary ratios from the rank before q onward. -/
def BinaryTail (H : Word) (q : ℕ) : Prop :=
  ∀ i ≥ q-1, binaryRatio H (i+1) ≤ binaryRatio H i

theorem binaryRatio_nonneg (H : Word) (i : ℕ) : 0 ≤ binaryRatio H i :=
  div_nonneg (profile_nonneg H _) (profile_nonneg H _)

theorem binaryRatio_zero_after (H : Word) {i : ℕ} (hi : H.sum < i) :
    binaryRatio H i = 0 := by
  simp [binaryRatio, (profile_eq_zero_iff H i).mpr hi]

theorem BinaryTail.le {H : Word} {q i j : ℕ} (h : BinaryTail H q)
    (hi : q-1 ≤ i) (hij : i ≤ j) : binaryRatio H j ≤ binaryRatio H i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero => simp
  | succ n ih => exact (h (i+n) (by omega)).trans (ih (by omega))

theorem binaryTilt_pos_iff {H : Word} {r : ℝ} {i : ℕ} (hr : 0 ≤ r) (hi : 1 ≤ i) :
    0 < binaryTilt H r i ↔ r < binaryRatio H i := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  rw [binaryTilt_succ, sub_pos, binaryRatio, Nat.add_sub_cancel]
  by_cases hn : n ≤ H.sum
  · exact (lt_div_iff₀ ((profile_pos_iff H n).mpr hn)).symm
  · rw [(profile_eq_zero_iff H n).mpr (by omega),
      (profile_eq_zero_iff H (n+1)).mpr (by omega), mul_zero, zero_div]
    simp [not_lt.mpr hr]

theorem binaryTilt_nonpos_iff {H : Word} {r : ℝ} {i : ℕ} (hr : 0 ≤ r) (hi : 1 ≤ i) :
    binaryTilt H r i ≤ 0 ↔ binaryRatio H i ≤ r := by
  simpa only [not_lt] using not_congr (binaryTilt_pos_iff (H := H) hr hi)

theorem BinaryTail.tilt_pos {H : Word} {q i j : ℕ} (h : BinaryTail H q)
    (hq : 2 ≤ q) (hi : q-1 ≤ i) (hij : i ≤ j) {r : ℝ} (hr : 0 ≤ r)
    (hj : 0 < binaryTilt H r j) : 0 < binaryTilt H r i :=
  (binaryTilt_pos_iff hr (by omega)).mpr <|
    ((binaryTilt_pos_iff hr (by omega)).mp hj).trans_le (h.le hi hij)

theorem BinaryTail.tilt_nonpos {H : Word} {q i j : ℕ} (h : BinaryTail H q)
    (hq : 2 ≤ q) (hi : q-1 ≤ i) (hij : i ≤ j) {r : ℝ} (hr : 0 ≤ r)
    (ha : binaryTilt H r i ≤ 0) : binaryTilt H r j ≤ 0 :=
  (binaryTilt_nonpos_iff hr (by omega)).mpr <|
    (h.le hi hij).trans ((binaryTilt_nonpos_iff hr (by omega)).mp ha)

theorem profile_prefix {H Y : Word} (h : H <+: Y) (n : ℕ) :
    profile (some H) n ≤ profile (some Y) n := by
  obtain ⟨S, rfl⟩ := h
  rw [profile_eq_card, profile_eq_card]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro U hu
  obtain ⟨hf, hw⟩ := mem_wordsOfWeight.mp hu
  exact mem_wordsOfWeight.mpr ⟨by simpa using fits_append hf (Fits.nil S), hw⟩

theorem coeff_binary_kernel_mul (F : PowerSeries ℝ) (n : ℕ) :
    coeff (n+2) (kernel 2 * F) = coeff n F + coeff (n+1) F - coeff (n+2) F := by
  rw [kernel_two, sub_mul, add_mul, one_mul, map_sub, map_add]
  have h := coeff_X_pow_mul F 1 (n+1)
  simp only [pow_one] at h
  rw [h, coeff_X_pow_mul]
  ring

theorem coeff_binary_gain_nonneg (H : Word) (hH : IsBinary H) (i : ℕ) :
    0 ≤ coeff i (gain 2 H) := by
  rw [gain_eq_append 2 H hH.bounded, map_sub, coeff_hostSeries, coeff_hostSeries]
  exact sub_nonneg.mpr (profile_prefix ⟨[2], rfl⟩ i)

theorem binary_rank_bound (H : Word) (hH : IsBinary H) (n : ℕ) :
    profile (some H) (n+2) ≤ profile (some H) (n+1) + profile (some H) n := by
  have hh := coeff_binary_gain_nonneg H hH (n+2)
  rw [gain, map_add, coeff_one, ite_eq_right (by omega : n+2 ≠ 0), zero_add,
    coeff_binary_kernel_mul, coeff_hostSeries, coeff_hostSeries, coeff_hostSeries] at hh
  linarith

theorem tilt_gain_pair (H : Word) (r : ℝ) (j : ℕ) :
    coeff (j+2) (tiltFactor r * gain 2 H) =
      binaryTilt H r j + binaryTilt H r (j+1) - binaryTilt H r (j+2) := by
  rw [show tiltFactor r * gain 2 H = tiltFactor r +
      kernel 2 * (tiltFactor r * hostSeries H) by unfold gain; ring,
    map_add, coeff_binary_kernel_mul]
  have hz : coeff (j+2) (tiltFactor r) = 0 := by
    rw [← mul_one (tiltFactor r), coeff_tilt_succ]
    simp [coeff_one]
  rw [hz, zero_add]
  rfl

theorem binaryTilt_predeficit {H : Word} {q : ℕ} (hq : FirstDeficit H q)
    (r : ℝ) {i : ℕ} (hi : i < q) :
    binaryTilt H r i = binaryFib (i+1) - r * binaryFib i := by
  cases i with
  | zero => simp
  | succ i => rw [binaryTilt_succ, hq.1 _ hi, hq.1 _ (by omega)]

private theorem sum_binaryFib (n : ℕ) :
    (∑ i ∈ Finset.range n, binaryFib i) = binaryFib (n+1)-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, binaryFib_add_two n]
      ring

theorem sum_binary_fib_tilt (r : ℝ) (s : ℕ) :
    1-r + ∑ i ∈ Finset.range s, (binaryFib (i+1)-r*binaryFib i) =
      binaryFib (s+2)-r*binaryFib (s+1) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_binaryFib]
  have hs := sum_binaryFib (s+1)
  rw [Finset.sum_range_succ'] at hs
  simp only [binaryFib_zero, add_zero] at hs
  rw [hs]
  ring

theorem deficit_tilt_prefix_sum {H : Word} {s : ℕ} (hs : FirstDeficit H s) (r : ℝ)
    (j : ℕ) (hj : j ≤ s) :
    1-r + ∑ i ∈ Finset.range j, binaryTilt H r i =
      binaryFib (j+2)-r*binaryFib (j+1) := by
  rw [← sum_binary_fib_tilt r j]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact binaryTilt_predeficit hs r (by omega)

/-- The first deficit drops below both adjacent unrestricted ratios. -/
theorem firstDeficit_ratio {H : Word} {s : ℕ} (hs : FirstDeficit H s) (hs2 : 2 ≤ s) :
    binaryRatio H s ≤ binaryRatio H (s-1) ∧
      binaryRatio H s ≤ binaryFib (s+2) / binaryFib (s+1) := by
  have hprev : profile (some H) (s-1) = binaryFib s := by
    rw [hs.1 _ (by omega), show s-1+1 = s by omega]
  have hprev' : profile (some H) (s-1-1) = binaryFib (s-1) := by
    rw [hs.1 _ (by omega), show s-1-1+1 = s-1 by omega]
  unfold binaryRatio
  rw [hprev, hprev']
  have hh : profile (some H) s / binaryFib s ≤ (binaryFib (s+1)-1) / binaryFib s :=
    div_le_div_of_nonneg_right (by linarith [hs.2]) (binaryFib_pos (by omega)).le
  obtain ⟨h₁, h₂⟩ := binary_deficit_cassini s hs2
  exact ⟨hh.trans h₁, hh.trans h₂⟩

theorem binary_ratio_scaled {H : Word} {i : ℕ} (hs : i-1 ≤ H.sum) :
    binaryRatio H i * profile (some H) (i-1) = profile (some H) i :=
  div_mul_cancel₀ _ (profile_pos_iff H _ |>.mpr hs).ne'

private theorem binaryTilt_next_bound {H : Word} {r : ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hpos : i ≤ H.sum) (hdec : binaryRatio H (i+1) ≤ binaryRatio H i) :
    binaryTilt H r (i+1) ≤ binaryRatio H i * binaryTilt H r i := by
  have hs := binary_ratio_scaled (H := H) (by omega : i-1 ≤ H.sum)
  have hs' := binary_ratio_scaled (H := H) (by omega : i+1-1 ≤ H.sum)
  rw [show i+1-1 = i by omega] at hs'
  have hh := mul_le_mul_of_nonneg_right hdec (profile_nonneg H i)
  rw [hs'] at hh
  have ht : binaryTilt H r i = profile (some H) i-r*profile (some H) (i-1) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    simp [binaryTilt_succ]
  rw [binaryTilt_succ, ht, mul_sub, ← mul_assoc, mul_comm (binaryRatio H i) r, mul_assoc, hs]
  linarith

private theorem support_of_tilt_pos {H : Word} {r : ℝ} {i : ℕ} (hr : 0 ≤ r)
    (hi : 1 ≤ i) (hp : 0 < binaryTilt H r i) : i ≤ H.sum := by
  by_contra! h
  have hh := (binaryTilt_pos_iff hr hi).mp hp
  rw [binaryRatio_zero_after H h] at hh
  exact not_lt_of_ge hr hh

private theorem deficit_shifted_sum {H : Word} {s : ℕ} (hs : FirstDeficit H s) (r : ℝ)
    (j : ℕ) (hj : j+1 < s) :
    (∑ i ∈ Finset.range (s-j), binaryTilt H r (j+i)) + binaryTilt H r (j+1) =
      binaryFib (s+2)-r*binaryFib (s+1) := by
  have hfull := deficit_tilt_prefix_sum hs r s le_rfl
  have hfirst := deficit_tilt_prefix_sum hs r j (by omega)
  have hlast := binaryTilt_predeficit hs r hj
  rw [show Finset.range s = Finset.range (j+(s-j)) by congr 1; omega,
    Finset.sum_range_add] at hfull
  linarith only [hfull, hfirst, hlast]

private theorem tilt_gain_pair_nonneg {H : Word} {s : ℕ}
    (hH : IsBinary H) (h : Leading (gain 2 H) s) (r : ℝ) (j : ℕ) (hj : j+2 ≤ s) :
    0 ≤ binaryTilt H r j + binaryTilt H r (j+1) - binaryTilt H r (j+2) := by
  rw [← tilt_gain_pair, coeff_tilt_succ, h.1 (j+1) (by omega), mul_zero, sub_zero]
  exact coeff_binary_gain_nonneg H hH _

private theorem tilt_pair_late_nonneg {H : Word} {s j : ℕ}
    (hs2 : 2 ≤ s) (hH : IsBinary H) (htail : BinaryTail H s)
    {r : ℝ} (hr : 0 ≤ r) (hj : s-1 ≤ j) (hj1 : 0 < binaryTilt H r (j+1)) :
    0 ≤ binaryTilt H r j + binaryTilt H r (j+1) - binaryTilt H r (j+2) := by
  have hj0 := htail.tilt_pos hs2 hj (Nat.le_succ j) hr hj1
  have hjmass := support_of_tilt_pos hr (by omega) hj0
  have hjmass' := support_of_tilt_pos hr (by omega) hj1
  have h1 := binaryTilt_next_bound (r := r) (by omega : 1 ≤ j) hjmass (htail j hj)
  have h2 := binaryTilt_next_bound (r := r) (by omega : 1 ≤ j+1) hjmass'
    (htail (j+1) (by omega))
  have hjp : 0 < profile (some H) j := (profile_pos_iff H j).mpr hjmass
  have hpp : 0 < profile (some H) (j-1) := (profile_pos_iff H _).mpr (by omega)
  have hrp : 0 < binaryRatio H j := div_pos hjp hpp
  have hcombined : binaryRatio H (j+1) ≤ 1 + 1 / binaryRatio H j := by
    rw [binaryRatio, binaryRatio, Nat.add_sub_cancel, one_div_div]
    apply (div_le_iff₀ hjp).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hjp.ne']
    have hb := binary_rank_bound H hH (j-1)
    rw [show j-1+2 = j+1 by omega, show j-1+1 = j by omega] at hb
    exact hb
  have hfin : binaryTilt H r (j+2) ≤ binaryTilt H r (j+1) + binaryTilt H r j := by
    calc
      _ ≤ binaryRatio H (j+1) * binaryTilt H r (j+1) := h2
      _ ≤ (1 + 1/binaryRatio H j) * binaryTilt H r (j+1) :=
        mul_le_mul_of_nonneg_right hcombined hj1.le
      _ = binaryTilt H r (j+1) + binaryTilt H r (j+1) / binaryRatio H j := by ring
      _ ≤ _ := add_le_add_right ((div_le_iff₀ hrp).mpr (by simpa only [mul_comm] using h1)) _
  linarith only [hfin]

private theorem join_previous_nonpos {H : Word} {s g n : ℕ} (hs : FirstDeficit H s)
    (hs2 : 2 ≤ s) (htail : BinaryTail H s) (hH : IsBinary H)
    (hsg : s ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (hz : binaryTilt (H ++ 2 :: unitHost g) r (n+2) = 0) :
    binaryTilt H r (n+1) ≤ 0 := by
  by_contra! hprev
  have hpos (i : ℕ) (hi : s-1 ≤ i) (hj : i ≤ n+1) :
      0 < binaryTilt H r i := htail.tilt_pos hs2 hi hj hr hprev
  have hr' := (binaryTilt_pos_iff hr (by omega : 1 ≤ s)).mp (hpos s (by omega) (by omega))
  have hgood : 0 < binaryFib (s+2)-r*binaryFib (s+1) := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ (binaryFib_pos (by omega))).mp
      (hr'.trans_le (firstDeficit_ratio hs hs2).2)
  by_cases hk : n+2 ≤ g+1
  · rw [binaryTilt_join_low H r g n hH hk,
      show Finset.range (n+1) = Finset.range (s+(n+1-s)) by congr 1; omega,
      Finset.sum_range_add] at hz
    have hsum : 0 ≤ ∑ i ∈ Finset.range (n+1-s), binaryTilt H r (s+i) := by
      apply Finset.sum_nonneg
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact (hpos (s+i) (by omega) (by omega)).le
    linarith only [hz, hsum, hgood, deficit_tilt_prefix_sum hs r s le_rfl]
  · obtain ⟨j, rfl⟩ : ∃ j, n = g+j := ⟨n-g, by omega⟩
    rw [binaryTilt_join_high H r g j hH] at hz
    by_cases hj : s-1 ≤ j
    · have hsum : 0 ≤ ∑ i ∈ Finset.range (g+1), binaryTilt H r (j+i) := by
        apply Finset.sum_nonneg
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact (hpos (j+i) (by omega) (by omega)).le
      linarith only [hz, hsum, hpos (j+1) (by omega) (by omega)]
    · rw [show Finset.range (g+1) = Finset.range ((s-j)+(g+1-(s-j))) by
        congr 1; omega, Finset.sum_range_add] at hz
      have hsum : 0 ≤ ∑ i ∈ Finset.range (g+1-(s-j)), binaryTilt H r (j+(s-j+i)) := by
        apply Finset.sum_nonneg
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact (hpos (j+(s-j+i)) (by omega) (by omega)).le
      linarith only [hz, hsum, hgood, deficit_shifted_sum hs r j (by omega)]

/-- A joined host cannot have a positive next tilt after its ratio cut. -/
theorem binary_join_no_rebound {H : Word} {s g n : ℕ} (hLead : Leading (gain 2 H) s)
    (htail : BinaryTail H s) (hH : IsBinary H) (hH0 : 0 < H.sum)
    (hsg : s+unitGapOrder g ≤ n+2) {r : ℝ} (hr : 0 ≤ r)
    (hz : binaryTilt (H ++ 2 :: unitHost g) r (n+2) = 0) :
    binaryTilt (H ++ 2 :: unitHost g) r (n+3) ≤ 0 := by
  have hs := firstDeficit_of_leading hLead
  have hs2 := firstDeficit_ge_two hs hH0
  by_cases hg : g = 0
  · subst g
    simp [unitGapOrder] at hsg
    rw [binaryTilt_join_zero H r n hH] at hz
    rw [show n+3 = (n+1)+2 by omega, binaryTilt_join_zero H r (n+1) hH]
    by_cases hp : 0 < binaryTilt H r (n+1)
    · have hn := htail.tilt_pos hs2 (show s-1 ≤ n by omega) (Nat.le_succ n) hr hp
      linarith only [hz, hp, hn]
    · exact add_nonpos (le_of_not_gt hp)
        (htail.tilt_nonpos hs2 (by omega) (Nat.le_succ _) hr (le_of_not_gt hp))
  · simp only [unitGapOrder, hg, ite_false] at hsg
    have hprev := join_previous_nonpos hs hs2 htail hH (by omega : s ≤ n) hr hz
    by_cases hk : n+2 ≤ g+1
    · rw [binaryTilt_join_low_step H r g n hH hH0 hk, hz, zero_add]
      exact hprev
    · obtain ⟨j, rfl⟩ : ∃ j, n = g+j := ⟨n-g, by omega⟩
      by_contra! hnew
      have hpair : 0 ≤ binaryTilt H r j + binaryTilt H r (j+1) - binaryTilt H r (j+2) := by
        by_cases hj : j+2 ≤ s
        · exact tilt_gain_pair_nonneg hH hLead r j hj
        · have hj1 : 0 < binaryTilt H r (j+1) := by
            by_contra! hn
            have ht (i : ℕ) (hi : j+1 ≤ i) : binaryTilt H r i ≤ 0 :=
              htail.tilt_nonpos hs2 (by omega) hi hr hn
            have hh := add_nonpos
              (Finset.sum_nonpos (fun i (_ : i ∈ Finset.range (g+1)) =>
                ht (j+1+i) (by omega))) (ht (j+1+1) (by omega))
            have hl := binaryTilt_join_high H r g (j+1) hH
            rw [show g+(j+1)+2 = g+j+3 by omega] at hl
            exact (not_le_of_gt hnew) (hl.trans_le hh)
          exact tilt_pair_late_nonneg hs2 hH htail hr (by omega) hj1
      linarith only [hprev, hpair, hz, hnew, binaryTilt_join_high_step H r g j hH]

private theorem binaryTail_join {H : Word} {s : ℕ} (hLead : Leading (gain 2 H) s)
    (htail : BinaryTail H s) (hH : IsBinary H) (hH0 : 0 < H.sum) (g : ℕ) :
    BinaryTail (H ++ 2 :: unitHost g) (s+unitGapOrder g) := by
  let J := H ++ 2 :: unitHost g
  let q := s+unitGapOrder g
  have hL : Leading (gain 2 J) q := leading_binary_join hH hLead g
  have hq := firstDeficit_of_leading hL
  have hq2 : 2 ≤ q := firstDeficit_ge_two hq (by simp [J, List.sum_append])
  intro i hi
  change binaryRatio J (i+1) ≤ binaryRatio J i
  by_cases he : i = q-1
  · rw [he, show q-1+1 = q by omega]
    exact (firstDeficit_ratio hq hq2).1
  by_cases hlarge : J.sum ≤ i
  · rw [binaryRatio_zero_after J (by omega : J.sum < i+1)]
    exact binaryRatio_nonneg J i
  have hqi : q ≤ i := by omega
  obtain ⟨n, rfl⟩ : ∃ n, i = n+2 := ⟨i-2, by omega⟩
  let r := binaryRatio J (n+2)
  have hz : binaryTilt J r (n+2) = 0 := by
    have h := binary_ratio_scaled (H := J) (i := n+2) (by omega)
    rw [show n+2-1 = n+1 by omega] at h
    change r * profile (some J) (n+1) = _ at h
    rw [binaryTilt_succ, h, sub_self]
  have hp := binary_join_no_rebound hLead htail hH hH0 hqi (binaryRatio_nonneg J _) hz
  exact (binaryTilt_nonpos_iff (binaryRatio_nonneg J _) (by omega)).mp hp

theorem exists_shortest_last (gs : List ℕ) (h : gs ≠ []) :
    ∃ (ts : List ℕ) (g : ℕ), gs.Perm (ts ++ [g]) ∧ (∀ a ∈ ts, g ≤ a) := by
  induction gs with
  | nil => contradiction
  | cons a gs ih =>
      by_cases hg : gs = []
      · subst gs
        exact ⟨[], a, List.Perm.refl _, by simp⟩
      obtain ⟨ts, g, hp, hall⟩ := ih hg
      by_cases ha : a ≤ g
      · refine ⟨ts ++ [g], a, (hp.cons a).trans (List.perm_append_singleton _ _).symm, ?_⟩
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact ha.trans (hall b hb)
        · rwa [List.mem_singleton.mp hb]
      · refine ⟨a :: ts, g, hp.cons a, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_of_not_ge ha
        · exact hall b hb

private theorem binaryTail_interval {H : Word} {N : ℕ}
    (h : hostSeries H = intervalSeries (N+1)) (q : ℕ) : BinaryTail H q := by
  have hf (i : ℕ) : profile (some H) i = if i ≤ N then 1 else 0 := by
    rw [← coeff_hostSeries, h, coeff_intervalSeries]
    simp only [Nat.lt_succ_iff]
  intro i hi
  unfold binaryRatio
  simp only [hf, Nat.add_sub_cancel]
  by_cases hnext : i+1 ≤ N
  · rw [ite_eq_left hnext, ite_eq_left (by omega : i ≤ N), ite_eq_left (by omega : i-1 ≤ N)]
  · rw [ite_eq_right hnext, zero_div]
    exact div_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

private theorem BinaryTail.transport {H Y : Word} {q : ℕ} (h : hostSeries H = hostSeries Y)
    (ht : BinaryTail H q) : BinaryTail Y q := by
  have he (i : ℕ) : profile (some H) i = profile (some Y) i := by
    simpa only [coeff_hostSeries] using congrArg (coeff (R := ℝ) i) h
  simpa only [BinaryTail, binaryRatio, he] using ht

/-- Appendix A.1. The ordinary ratios are nonincreasing from the rank before
    the first deficit, allowing a zero immediately after the support. -/
theorem binary_after_deficit (X : Word) (hX : IsBinary X) (q : ℕ)
    (hq : FirstDeficit X q) : BinaryTail X q := by
  induction q using Nat.strong_induction_on generalizing X with
  | ind q ih =>
      obtain ⟨gs, hgs, rfl⟩ := exists_gapHost X hX
      obtain ⟨ts, g, hp, hmin⟩ := exists_shortest_last gs hgs
      have he := (firstDeficit_unique hq (gap_firstDeficit gs hgs)).trans (gap_order_perm hp)
      apply BinaryTail.transport (gap_series_perm hp).symm
      by_cases hts : ts = []
      · subst ts
        exact binaryTail_interval (by simpa [gapHost] using hostSeries_unit g) q
      have hs : q = gapOrder ts + unitGapOrder g := by simpa [gapOrder] using he
      rw [gapHost_snoc ts g hts, hs]
      by_cases hz : (gapHost ts).sum = 0
      · -- A shortest final gap leaves an empty arm only for a singleton two.
        cases ts with
        | nil => contradiction
        | cons a ts =>
            have ha := hmin a List.mem_cons_self
            simp [gapHost, unitHost, List.sum_append] at hz
            have ha0 : a = 0 := by omega
            have hg : g = 0 := by omega
            have ht : ts = [] := by
              cases ts with
              | nil => rfl
              | cons k ks => simp [List.sum_append] at hz
            subst_vars
            apply binaryTail_interval (N := 2)
            change hostSeries (gapHost [0,0]) = _
            rw [one_two_series]
            simp [intervalSeries, Finset.sum_range_succ]
      have hH := gapHost_binary ts
      have hlt : gapOrder ts < q := by
        have : 0 < unitGapOrder g := by unfold unitGapOrder; split <;> decide
        omega
      exact binaryTail_join (leading_gapGain ts hts)
        (ih _ hlt _ hH (gap_firstDeficit ts hts)) hH (Nat.pos_of_ne_zero hz) g

/-- The binary host satisfies the ordinary determinant implication (O). -/
theorem binary_ordinary (X : Word) (hX : IsBinary X) : OrdinaryCondition X := by
  obtain ⟨q, hq⟩ := exists_firstDeficit X hX
  have ht := binary_after_deficit X hX q hq
  intro n hn
  by_cases hmass : X.sum < n+2
  · rw [(profile_eq_zero_iff X (n+2)).mpr hmass,
      (profile_eq_zero_iff X (n+3)).mpr (by omega)]
    simp
  have hq' : q ≤ n+2 := by
    by_contra! h
    rw [hq.1 _ (by omega), hq.1 _ (by omega)] at hn
    unfold binaryFib at hn
    exact (not_le_of_gt (by exact_mod_cast Nat.fib_lt_fib_succ (show 2 ≤ n+2 by omega) :
      (Nat.fib (n+2) : ℝ) < (Nat.fib (n+3) : ℝ))) hn
  have hstep := ht (n+2) (by omega)
  have hp : 0 < profile (some X) (n+2) := (profile_pos_iff X _).mpr (by omega)
  have hp' : 0 < profile (some X) (n+1) := (profile_pos_iff X _).mpr (by omega)
  unfold binaryRatio at hstep
  rw [show n+2+1-1 = n+2 by omega, show n+2-1 = n+1 by omega] at hstep
  have hh := (div_le_div_iff₀ hp hp').mp hstep
  simpa only [mul_comm, pow_two] using hh

end Vatter
