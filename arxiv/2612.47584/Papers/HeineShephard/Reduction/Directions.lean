/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Reduction.ReferencePairs

/-!
# The base-four directions in §6.3

We store the digits in their order after the radix point, so the first
digit is the *last* map applied. The empty word gives the vertical segment.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

/-- A digit in base four. -/
abbrev Digit := Fin 4
/-- Finite base-four digit strings. -/
abbrev Digits := List Digit

/-- The map updating a direction when the digit `a` is prefixed. -/
def R (a : Digit) : P2 →L[ℝ] P2 := tilt a.val 4

@[simp] theorem R_apply (a : Digit) (v : P2) :
    R a v = (v.1 + a.val * v.2, 4 * v.2) := rfl

theorem R_norm (a : Digit) (v : P2) : ‖R a v‖ ≤ 4 * ‖v‖ := by
  have ha : (a.val : ℝ) ≤ 3 := by exact_mod_cast (show a.val ≤ 3 by omega)
  have hx : |v.1| ≤ ‖v‖ := by simp [Prod.norm_def]
  have hy : |v.2| ≤ ‖v‖ := by simp [Prod.norm_def]
  rw [R_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.val)]
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg v.2)]
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

/-- The terminating base-four fraction with the given fractional digits. -/
def slope : Digits → ℝ
  | [] => 0
  | a :: w => (a.val + slope w) / 4

/-- The direction of unit vertical component at the indicated fraction. -/
def dir (w : Digits) : P2 := (slope w, 1)
/-- The integral direction obtained by clearing the denominator. -/
def vector (w : Digits) : P2 := ((4 : ℝ)^w.length) • dir w

theorem R_dir (a : Digit) (w : Digits) : R a (dir w) = (4 : ℝ) • dir (a :: w) := by
  ext <;> simp [dir, slope]
  ring

theorem vector_cons (a : Digit) (w : Digits) : vector (a :: w) = R a (vector w) := by
  rw [vector, vector, List.length_cons, pow_succ, mul_smul, map_smul, R_dir]

theorem example_201 : R 2 (R 0 (R 1 (0, 1))) = (33, 64) ∧ slope [2, 0, 1] = 33 / 64 := by
  norm_num [slope]

theorem slope_bounds (w : Digits) : 0 ≤ slope w ∧ slope w < 1 := by
  induction w with
  | nil => simp [slope]
  | cons a w ih =>
    have ha : (a.val : ℝ) ≤ 3 := by exact_mod_cast (show a.val ≤ 3 by omega)
    rw [slope]
    constructor <;> linarith [ih.1, ih.2, Nat.cast_nonneg (α := ℝ) a.val]

theorem dir_norm (w : Digits) : ‖dir w‖ = 1 := by
  rw [dir, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg (slope_bounds w).1,
    norm_one, max_eq_right (slope_bounds w).2.le]

/-- No trailing zero, allowing the empty expansion. -/
def Normal (w : Digits) : Prop := w.reverse.head? ≠ some 0
/-- Canonical terminating base-four expansions. -/
abbrev Word := {w : Digits // Normal w}

@[simp] theorem normal_nil : Normal [] := by simp [Normal]

theorem normal_cons (a : Digit) {w : Digits} (hw : w ≠ []) : Normal (a :: w) ↔ Normal w := by
  have h : w.reverse ≠ [] := by simpa using hw
  unfold Normal
  rw [List.reverse_cons, List.head?_append_of_ne_nil _ h]

theorem normal_tail {a : Digit} {w : Digits} (h : Normal (a :: w)) : Normal w := by
  by_cases hw : w = []
  · rw [hw]
    exact normal_nil
  exact (normal_cons a hw).mp h

private theorem slope_lt {a b : Digit} (hab : a < b) (w v : Digits) :
    slope (a :: w) < slope (b :: v) := by
  have h : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from hab)
  rw [slope, slope]
  linarith [(slope_bounds w).2, (slope_bounds v).1]

private theorem split_slope {a b : Digit} {w v : Digits}
    (h : slope (a :: w) = slope (b :: v)) : a = b ∧ slope w = slope v := by
  have ha : a = b := le_antisymm (le_of_not_gt fun h' => (slope_lt h' v w).ne h.symm)
    (le_of_not_gt fun h' => (slope_lt h' w v).ne h)
  subst b
  rw [slope, slope] at h
  exact ⟨rfl, by linarith⟩

private theorem slope_zero {w : Digits} (hw : Normal w) (h : slope w = 0) : w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨rfl, ht⟩ := split_slope (b := 0) (v := []) (h.trans (by simp [slope]))
    obtain rfl := ih (normal_tail hw) ht
    simp [Normal] at hw

/-- Distinct permitted words give distinct directions, including the empty word. -/
theorem slope_injective : Function.Injective (fun w : Word => slope w.val) := by
  rintro ⟨w, hw⟩ ⟨v, hv⟩ h
  apply Subtype.ext
  change slope w = slope v at h
  change w = v
  induction w generalizing v with
  | nil => exact (slope_zero hv h.symm).symm
  | cons a w ih =>
    cases v with
    | nil => exact slope_zero hw h
    | cons b v =>
      obtain ⟨rfl, he⟩ := split_slope h
      exact congrArg (List.cons a) (ih (normal_tail hw) v (normal_tail hv) he)

/-- Every terminating base-four expansion in the half-open unit interval occurs. -/
theorem terminating (k i : ℕ) (hi : i < 4 ^ k) :
    ∃ w : Word, slope w.val = (i : ℝ) / 4 ^ k := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    exact ⟨⟨[], normal_nil⟩, by simp [slope, this]⟩
  | succ k ih =>
    rw [pow_succ, mul_comm] at hi
    let a : Digit := ⟨i / 4^k, (Nat.div_lt_iff_lt_mul (by positivity)).mpr hi⟩
    obtain ⟨⟨w, hw⟩, he⟩ := ih (i % 4^k) (Nat.mod_lt _ (by positivity))
    have ht : slope (a :: w) = i / (4 : ℝ) ^ (k + 1) := by
      have h : (4 : ℝ)^k * a.val + ↑(i % 4^k) = i := by
        exact_mod_cast Nat.div_add_mod i (4^k)
      rw [slope, he, pow_succ]
      field_simp
      linarith
    by_cases hw' : w = []
    · subst w
      by_cases ha : a = 0
      · exact ⟨⟨[], normal_nil⟩, by rw [← ht, ha]; simp [slope]⟩
      exact ⟨⟨[a], by simpa [Normal] using ha⟩, ht⟩
    exact ⟨⟨a :: w, (normal_cons a hw').mpr hw⟩, ht⟩

end Papers.HeineShephard.Arithmetic.Radix
end
