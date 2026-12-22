module

public import FallAlgebra

/-!
# Finite integer coefficient vectors

The three local tests inspect at most four successive coefficients. Once
a repeated block has length four, a longer block gives the same boundary
windows and all-equal interior windows.
-/

@[expose] public section


namespace Vatter

open PowerSeries

/-- A coefficient vector extended by zero past its right end. -/
def vectorEntry : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: v, n+1 => vectorEntry v n

@[simp] theorem vectorEntry_nil (n : ℕ) : vectorEntry [] n = 0 := rfl
@[simp] theorem vectorEntry_cons_zero (a : ℤ) (v : List ℤ) : vectorEntry (a::v) 0 = a := rfl
@[simp] theorem vectorEntry_cons_succ (a : ℤ) (v : List ℤ) (n : ℕ) :
    vectorEntry (a::v) (n+1) = vectorEntry v n := rfl

theorem vectorEntry_zero_after (v : List ℤ) {i : ℕ} (h : v.length ≤ i) :
    vectorEntry v i = 0 := by
  induction v generalizing i with
  | nil => rfl
  | cons a v ih =>
      cases i with
      | zero => simp at h
      | succ i => exact ih (by simpa using h)

theorem vectorEntry_append_left (p q : List ℤ) {i : ℕ} (h : i < p.length) :
    vectorEntry (p++q) i = vectorEntry p i := by
  induction p generalizing i with
  | nil => simp at h
  | cons a p ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih (by simpa using h)

theorem vectorEntry_append_right (p q : List ℤ) {i : ℕ} (h : p.length ≤ i) :
    vectorEntry (p++q) i = vectorEntry q (i-p.length) := by
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
      cases i with
      | zero => simp at h
      | succ i => simpa [Nat.succ_sub_succ_eq_sub] using ih (by simpa using h)

theorem vectorEntry_replicate (k : ℕ) (a : ℤ) {i : ℕ} (h : i < k) :
    vectorEntry (List.replicate k a) i = a := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih (by omega)

/-- A finite integer vector as a real formal series. -/
noncomputable def vectorSeries (v : List ℤ) : PowerSeries ℝ := mk fun n => (vectorEntry v n : ℝ)

@[simp] theorem coeff_vectorSeries (v : List ℤ) (n : ℕ) :
    coeff n (vectorSeries v) = (vectorEntry v n : ℝ) := coeff_mk _ _

@[simp] theorem vectorSeries_nil : vectorSeries [] = 0 := by
  ext n
  simp

@[simp] theorem vectorSeries_cons (a : ℤ) (v : List ℤ) :
    vectorSeries (a::v) = C (a : ℝ) + X*vectorSeries v := by
  ext n
  rw [map_add]
  cases n with
  | zero => simp
  | succ n =>
      simp only [coeff_vectorSeries, vectorEntry_cons_succ, coeff_succ_C,
        coeff_X_mul_succ, zero_add]

/-- An entry measured backwards from n, with zero also to the left of degree zero. -/
def vectorWindow (v : List ℤ) (n d : ℕ) : ℤ :=
  if d ≤ n then vectorEntry v (n-d) else 0

/-- The three local tests used for the short falling-rank proof. -/
def VectorTests (w : ℕ → ℤ) (n : ℕ) (deficit : ℤ) (pay : Prop) : Prop :=
  0 ≤ w 0 + w 1 + w 2 ∧
    (pay → w 1 < 0 → 0 ≤ w 0 + 2*w 1 + w 2) ∧
    (3 ≤ n → w 0 ≤ w 1 + w 2 + w 3 + deficit)

instance {w : ℕ → ℤ} {n : ℕ} {deficit : ℤ} {pay : Prop} [Decidable pay] :
    Decidable (VectorTests w n deficit pay) := by
  unfold VectorTests
  infer_instance

theorem vectorTests_of_finite (v : List ℤ) (deficit : ℕ → ℤ) (pay : Prop)
    (hd : ∀ n, 0 ≤ deficit n)
    (h : ∀ n : Fin (v.length+3), VectorTests (vectorWindow v n) n (deficit n) pay) (n : ℕ) :
    VectorTests (vectorWindow v n) n (deficit n) pay := by
  by_cases hn : n < v.length+3
  · exact h ⟨n, hn⟩
  have he (d : ℕ) (hd : d ≤ 3) : vectorWindow v n d = 0 := by
    rw [vectorWindow, ite_eq_left (by omega), vectorEntry_zero_after v (by omega)]
  unfold VectorTests
  rw [he 0 (by decide), he 1 (by decide), he 2 (by decide), he 3 (by decide)]
  simpa using fun _ : 3 ≤ n => hd n

private theorem entry_repeat_prefix (p s : List ℤ) (a : ℤ) {k i : ℕ}
    (hi : i < p.length) :
    vectorEntry (p++List.replicate k a++s) i = vectorEntry p i := by
  rw [List.append_assoc, vectorEntry_append_left p _ hi]

private theorem entry_repeat_middle (p s : List ℤ) (a : ℤ) {k i : ℕ}
    (h₁ : p.length ≤ i) (h₂ : i < p.length+k) :
    vectorEntry (p++List.replicate k a++s) i = a := by
  rw [List.append_assoc, vectorEntry_append_right p _ h₁,
    vectorEntry_append_left (List.replicate k a) s (by simp; omega)]
  exact vectorEntry_replicate k a (by omega)

private theorem entry_repeat_suffix (p s : List ℤ) (a : ℤ) {k i : ℕ}
    (hi : p.length+k ≤ i) :
    vectorEntry (p++List.replicate k a++s) i = vectorEntry s (i-(p.length+k)) := by
  rw [vectorEntry_append_right (p++List.replicate k a) s (by simp; omega)]
  simp

private theorem repeat_window_equiv (p s : List ℤ) (a : ℤ) {k : ℕ} (hk : 4 ≤ k)
    (n : ℕ) :
    ∃ m, (3 ≤ n ↔ 3 ≤ m) ∧ ∀ d ≤ 3,
      vectorWindow (p++List.replicate k a++s) n d =
        vectorWindow (p++List.replicate 4 a++s) m d := by
  by_cases hleft : n < p.length+4
  · refine ⟨n, Iff.rfl, ?_⟩
    intro d hd
    unfold vectorWindow
    split_ifs with h
    · by_cases hp : n-d < p.length
      · rw [entry_repeat_prefix p s a hp, entry_repeat_prefix p s a hp]
      · rw [entry_repeat_middle p s a (by omega) (by omega),
          entry_repeat_middle p s a (by omega) (by omega)]
    · rfl
  by_cases hmid : n < p.length+k
  · refine ⟨p.length+3, by omega, ?_⟩
    intro d hd
    rw [vectorWindow, vectorWindow, ite_eq_left (by omega : d ≤ n),
      ite_eq_left (by omega : d ≤ p.length+3),
      entry_repeat_middle p s a (by omega) (by omega),
      entry_repeat_middle p s a (by omega) (by omega)]
  · let m := n-(k-4)
    refine ⟨m, by dsimp [m]; omega, ?_⟩
    intro d hd
    have hm : p.length+4 ≤ m := by dsimp [m]; omega
    rw [vectorWindow, vectorWindow, ite_eq_left (by omega : d ≤ n), ite_eq_left (by omega : d ≤ m)]
    by_cases ht : p.length+k ≤ n-d
    · rw [entry_repeat_suffix p s a ht, entry_repeat_suffix p s a (by dsimp [m]; omega)]
      congr 1
      dsimp [m]
      omega
    · rw [entry_repeat_middle p s a (by omega) (by omega),
        entry_repeat_middle p s a (by omega) (by dsimp [m]; omega)]

/-- Four copies suffice for every local test on a long repeated block. -/
theorem vectorTests_repeat (p s : List ℤ) (a : ℤ) {lo : ℕ} (hlo : lo ≤ 4)
    (hsmall : ∀ k, lo ≤ k → k ≤ 4 → ∀ n,
      VectorTests (vectorWindow (p++List.replicate k a++s) n) n 0 True)
    {k : ℕ} (hk : lo ≤ k) (n : ℕ) :
    VectorTests (vectorWindow (p++List.replicate k a++s) n) n 0 True := by
  by_cases hshort : k ≤ 4
  · exact hsmall k hk hshort n
  obtain ⟨m, hm, hsame⟩ := repeat_window_equiv p s a (by omega : 4 ≤ k) n
  have ht := hsmall 4 hlo le_rfl m
  unfold VectorTests at ht ⊢
  rw [hsame 0 (by decide), hsame 1 (by decide), hsame 2 (by decide),
    hsame 3 (by decide), hm]
  exact ht

end Vatter
