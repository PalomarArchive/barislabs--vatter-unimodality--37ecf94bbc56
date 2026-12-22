module

public import BinaryGeometric
public import PairInterface
public import WitnessBounds

/-! The actual terminal windows of the binary comparison. -/

@[expose] public section


namespace VatterBinaryArm

open PowerSeries Vatter

noncomputable section

theorem tilt_of_positive {Y : Word} {r : ℝ} {i : ℕ} (hi : 0 < i) :
    binaryTilt Y r i = profile (some Y) i - r * profile (some Y) (i - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [binaryTilt_succ, Nat.succ_sub_one]

theorem window_tilt {Y : Word} {j d : ℕ} {r : ℝ} (hd : d ≤ j) :
    (∑ a ∈ Finset.range d, binaryTilt Y r (j-a)) =
      witnessWindowSum Y j d - r * witnessWindowSum Y (j-1) d := by
  rw [← witnessWindowSum_tilt]
  apply Finset.sum_congr rfl
  intro a ha
  exact tilt_of_positive (by have := Finset.mem_range.mp ha; omega)

theorem witness_in_support {M v : ℕ} {Y : Word} (hv : M < v)
    (hl : 1 < witnessRate M Y v) : v ≤ Y.sum := by
  have hr := hl.trans_le (witnessRate_le_cumulativeRatio hv (by omega) Y)
  have hc := mul_lt_mul_of_pos_right hr (realCum_pos Y (v-1))
  rw [one_mul, realRatio_mul, realCum_succ, show v-1+1=v by omega] at hc
  exact (profile_pos_iff Y v).mp (by linarith only [hc])

private theorem three_window_positive {v : ℕ} {Y : Word} (hv : v ≤ Y.sum) :
    0 < witnessWindowSum Y (v-1) 3 := by
  apply Finset.sum_pos'
  · exact fun a _ => profile_nonneg Y _
  · exact ⟨0, by simp, (profile_pos_iff Y _).mpr (by omega)⟩

theorem binary_full_window {Y : Word} {s v : ℕ} (hY : IsBinary Y)
    (hs : FirstDeficit Y s) (hv : 4 ≤ v) (hsv : s < v) (hsup : v ≤ Y.sum) :
    witnessWindowRatio Y v 3 = witnessRate 3 Y v := by
  let r := witnessWindowRatio Y v 3
  let W := binaryTilt Y r
  have hd := three_window_positive hsup
  have hr : 0 ≤ r := div_nonneg (witnessWindowSum_nonneg Y v 3) hd.le
  have hz : W v + W (v-1) + W (v-2) = 0 := by
    have he := window_tilt (Y := Y) (j := v) (d := 3) (r := r) (by omega)
    change (∑ a ∈ Finset.range 3, W (v-a)) = _ at he
    have hc : r * witnessWindowSum Y (v-1) 3 = witnessWindowSum Y v 3 :=
      div_mul_cancel₀ _ hd.ne'
    norm_num [Finset.sum_range_succ] at he
    linarith only [he, hc]
  have hs2 : 2 ≤ s := firstDeficit_ge_two hs (by omega)
  have ht := binary_after_deficit Y hY s hs
  have hstep {i k : ℕ} (hi : v-2 ≤ i) (hik : i ≤ k) (hp : 0 < W k) : 0 < W i :=
    ht.tilt_pos hs2 (by omega) hik hr hp
  have hlast {i : ℕ} (hi : v ≤ i) : W i ≤ 0 := by
    by_contra! hp
    linarith only [hz, hstep (i := v) (by omega) hi hp,
      hstep (i := v-1) (by omega) (by omega) hp,
      hstep (i := v-2) le_rfl (by omega) hp]
  apply le_antisymm (witnessWindowRatio_le_witnessRate Y (by omega) (by omega))
  apply (witnessRate_le_iff_mul (by omega : 3 < v) hr).mpr
  constructor
  · intro i hi
    have hi' : W i ≤ 0 := hlast (by omega)
    change binaryTilt Y r i ≤ 0 at hi'
    rw [tilt_of_positive (by omega : 0 < i)] at hi'
    exact sub_nonpos.mp hi'
  · intro d hd₁ hd₃
    apply sub_nonpos.mp
    rw [← window_tilt (by omega : d ≤ v)]
    have htwo : W v + W (v-1) ≤ 0 := by
      by_contra! he
      have hh : 0 < W (v-1) := by linarith only [he, hlast le_rfl]
      linarith only [he, hz, hstep (i := v-2) le_rfl (by omega) hh]
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl | rfl | rfl
    · simpa [Finset.sum_range_succ, W] using hlast le_rfl
    · simpa [Finset.sum_range_succ, W] using htwo
    · simpa [Finset.sum_range_succ, W] using hz.le

theorem full_window_tilts {Y : Word} {v : ℕ} (h : witnessWindowRatio Y v 3 = witnessRate 3 Y v)
    (hv : 4 ≤ v) (hsup : v ≤ Y.sum) :
    let W := binaryTilt Y (witnessRate 3 Y v)
    W v + W (v-1) + W (v-2) = 0 ∧ W v ≤ 0 := by
  have hz := witnessWindow_tilt_eq_zero h (three_window_positive hsup)
  have h₁ := witnessWindow_tilt_nonpos (by omega : 3 < v) (Y := Y) (by omega : 1 ≤ 3)
  norm_num [Finset.sum_range_succ] at hz h₁
  dsimp only
  rw [tilt_of_positive (by omega : 0 < v), tilt_of_positive (by omega : 0 < v-1),
    tilt_of_positive (by omega : 0 < v-2)]
  exact ⟨by linarith only [hz], sub_nonpos.mpr h₁⟩

theorem binary_earlier_ratio {Y : Word} {s v i : ℕ} (hY : IsBinary Y)
    (hs : FirstDeficit Y s) (hv : 4 ≤ v) (hsv : s < v) (hsup : v ≤ Y.sum)
    (hi : s-1 ≤ i) (hiv : i ≤ v-2) :
    witnessRate 3 Y v ≤ binaryRatio Y i := by
  let r := witnessRate 3 Y v
  let W := binaryTilt Y r
  have ht := binary_after_deficit Y hY s hs
  have h := binary_full_window hY hs hv hsv hsup
  have hz := (full_window_tilts h hv hsup).1
  have hfirst : r ≤ binaryRatio Y (v-2) := by
    by_contra! hh
    have hneg (a : ℕ) (ha : v-2 ≤ a) (ha' : a ≤ v) : W a < 0 := by
      have hratio := (ht.le (by omega : s-1 ≤ v-2) ha).trans_lt hh
      have hp := (profile_pos_iff Y (a-1)).mpr (by omega)
      change binaryTilt Y r a < 0
      rw [tilt_of_positive (by omega : 0 < a), sub_neg]
      exact (div_lt_iff₀ hp).mp hratio
    linarith only [hz, hneg v (by omega) le_rfl, hneg (v-1) (by omega) (by omega),
      hneg (v-2) le_rfl (by omega)]
  exact hfirst.trans (ht.le hi hiv)

end

end VatterBinaryArm

#print axioms VatterBinaryArm.witness_in_support
#print axioms VatterBinaryArm.binary_full_window
#print axioms VatterBinaryArm.binary_earlier_ratio

