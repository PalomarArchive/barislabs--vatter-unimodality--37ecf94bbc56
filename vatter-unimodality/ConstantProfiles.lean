module

public import EarlyCuts

/-! Empty, unit and singleton hosts have constant ranks on their support. -/

@[expose] public section


namespace Vatter

open Set

/-- One fitting list at each rank on the support. -/
def ConstantProfile (T : Word) : Prop :=
  ∀ i, profile (some T) i = if i ≤ T.sum then 1 else 0

private theorem constantProfile_of_unique (T : Word)
    (unique : ∀ U V : Word, Fits U T → Fits V T → U.sum = V.sum → U = V) :
    ConstantProfile T := by
  intro i
  by_cases hi : i ≤ T.sum
  · rw [ite_eq_left hi, profile_eq_card]
    obtain ⟨U, hU, hsum⟩ := exists_fit_sum T i hi
    have hsing : wordsOfWeight T i = {U} := by
      ext V
      simp only [mem_wordsOfWeight, Finset.mem_singleton]
      exact ⟨fun ⟨hV, h⟩ => unique V U hV hU (h.trans hsum.symm),
        by rintro rfl; exact ⟨hU, hsum⟩⟩
    rw [hsing, Finset.card_singleton, Nat.cast_one]
  · rw [ite_eq_right hi, (profile_eq_zero_iff T i).mpr (lt_of_not_ge hi)]

private theorem fits_units {U T : Word} (h : Fits U T) (hT : Bounded 1 T) :
    ∀ a ∈ U, a = 1 := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih fun a ha => hT a (List.mem_cons_of_mem _ ha)
  | @take d a U T hd hda hfit ih =>
      intro k hk
      obtain rfl | hk := List.mem_cons.mp hk
      · have ha := hT a List.mem_cons_self
        omega
      · exact ih (fun q hq => hT q (List.mem_cons_of_mem _ hq)) k hk

theorem constantProfile_of_units {T : Word} (hT : Bounded 1 T) : ConstantProfile T := by
  apply constantProfile_of_unique
  intro U V hU hV hsum
  have form {W : Word} (hW : Fits W T) : W = List.replicate W.sum 1 := by
    rw [List.eq_replicate_of_mem (fits_units hW hT)]
    simp
  rw [form hU, form hV, hsum]

private theorem fits_singleton_weight {a : ℕ} {U : Word} (h : Fits U [a]) :
    U = if U.sum = 0 then [] else [U.sum] := by
  obtain ⟨V, hV, hcomp⟩ := fits_iff_sublist.mp h
  have hlen : U.length ≤ 1 := hcomp.length_eq ▸ hV.length_le
  cases U with
  | nil => simp
  | cons d U =>
      have hu : U = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst U
      simp [h.pos_of_mem List.mem_cons_self |>.ne']

theorem constantProfile_singleton (a : ℕ) : ConstantProfile [a] := by
  apply constantProfile_of_unique
  intro U V hU hV hw
  calc
    U = (if U.sum = 0 then [] else [U.sum]) := fits_singleton_weight hU
    _ = _ := by rw [hw, ← fits_singleton_weight hV]

theorem ConstantProfile.ordinary {T : Word} (h : ConstantProfile T) : OrdinaryCondition T := by
  intro n _
  rw [h, h, h]
  split_ifs <;> norm_num
  omega

theorem ConstantProfile.smoothedOrder {T : Word} (h : ConstantProfile T) {b l γ : ℝ}
    (hb : 0 ≤ b) (hl : 1 ≤ l) : SmoothedOrder b l γ (some T) := by
  apply smoothedOrder_of_post hb
  intro i _ _
  by_cases hi : i + 1 ≤ T.sum
  · rw [h (i + 1), ite_eq_left hi, h i, ite_eq_left (by omega), mul_one]
    exact hl
  · rw [h (i + 1), ite_eq_right hi]
    exact mul_nonneg (zero_le_one.trans hl) (profile_nonneg T i)

theorem constantProfile_empty : ConstantProfile [] := constantProfile_of_units (by simp [Bounded])

/-- A maximum at the beginning is excluded by swapping the two arms. -/
theorem no_geometric_failure_start {M : ℕ} (hM : 3 ≤ M) {H : Word} (hH : Bounded M H)
    (hH₁ : 0 < H.sum) {b : ℝ} (hb : b ∈ Icc 0 1)
    (hG : SmoothedOrder b (pathRate b) (pathCorrection M b) (some H)) :
    SmoothedOrder b (pathRate b) (pathCorrection M b) (some (M :: H)) := by
  intro i hi hn
  have hswap (j : ℕ) : pathCoeff M b (some (M :: H)) j = pathCoeff M b (some (H ++ [M])) j :=
    pathCoeff_max_swap (by simp [Bounded] : Bounded M []) hH b j
  change pathCoeff M b (some (M :: H)) i ≤ 0 at hn
  change pathCoeff M b (some (M :: H)) (i + 1) ≤ 0
  rw [hswap] at hn ⊢
  exact no_geometric_failure_end hM hH hH₁ hb hG i hi hn

theorem no_ordinary_failure_start {M k : ℕ} (hM : 3 ≤ M) {H : Word} (hH : Bounded M H)
    (hH₁ : 0 < H.sum) (hO : OrdinaryCondition H) : ¬ OrdinaryFailure (M :: H) k := by
  intro h
  exact no_ordinary_failure_end hM hH hH₁ hO
    (h.max_swap (H := []) (by simp [Bounded]) hH)

end Vatter
