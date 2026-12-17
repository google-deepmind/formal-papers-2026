module

/-
Formalization of Lemmas 4.5 and 4.25 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the interpolation path

Write `F k l` for the expected log fractional moment with `k` pairs and `l` single-site
fields. The one-step inequality compares adding one pair with twice the cost of a single
field. To compare with two *successive* fields, average over a window of `H` possible
numbers of fields. The second differences then telescope. The reserve of free sites
also keeps the cost of sampling without replacement below `B/H` per step.
-/

public section
namespace Papers.arxiv_2610_40510.Interpolation

open Finset

variable {M H : ℕ} {F : ℕ → ℕ → ℝ} {B C : ℝ}

/-- Increment bounds in the triangle `2 k + l ≤ 2 M`. -/
structure PathBounds (M : ℕ) (F : ℕ → ℕ → ℝ) (B C : ℝ) : Prop where
  /-- Uniform bound for the magnitude of a site increment. -/
  cost : 0 ≤ B
  /-- The logarithmic field-field contribution is nonpositive. -/
  edge : C ≤ 0
  /-- Adding a single field cannot increase the fractional moment. -/
  field : ∀ k l, 2 * k + l + 1 ≤ 2 * M → -B ≤ F k (l + 1) - F k l ∧
    F k (l + 1) - F k l ≤ 0
  /-- Adding a pair cannot increase the fractional moment. -/
  pair : ∀ k, k < M → F (k + 1) 0 ≤ F k 0
  /-- Comparison of the two increments with the diagonal error. -/
  step : ∀ k l, 2 * k + l + 2 ≤ 2 * M →
    F (k + 1) l - F k l + C ≤ 2 * (F k (l + 1) - F k l) +
      B / ((2 * M - (2 * k + l) : ℕ) : ℝ)

namespace PathBounds

private lemma fields_aux (h : PathBounds M F B C) {k l t : ℕ}
    (ht : 2 * k + (l + t) ≤ 2 * M) :
    F k l ≤ F k (l + t) + (t : ℝ) * B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith [ih (by omega), (h.field k (l + t) (by omega)).1]

lemma fields (h : PathBounds M F B C) {k i j : ℕ} (hij : i ≤ j)
    (hj : 2 * k + j ≤ 2 * M) :
    F k i ≤ F k j + ((j : ℝ) - i) * B := by
  have he := h.fields_aux (k := k) (l := i) (t := j - i) (by omega)
  rwa [Nat.add_sub_of_le hij, Nat.cast_sub hij] at he

private lemma pairs (h : PathBounds M F B C) {k : ℕ} (hk : k ≤ M) : F M 0 ≤ F k 0 := by
  induction hk using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k hk ih => exact ih.trans (h.pair _ hk)

private noncomputable def window (F : ℕ → ℕ → ℝ) (H k l : ℕ) : ℝ :=
  ∑ i ∈ range H, F k (l + i)

private lemma window_step (h : PathBounds M F B C) (hH : 0 < H) {k l : ℕ}
    (hl : 2 * k + l + 2 * H + 2 ≤ 2 * M) :
    window F H (k + 1) l + (H : ℝ) * C ≤ window F H k (l + 2) + 2 * B := by
  let D := fun i => F k (l + i + 1) - F k (l + i)
  have pH : 0 < (H : ℝ) := by positivity
  have hstep (i : ℕ) (hi : i ∈ range H) :
      F (k + 1) (l + i) + C ≤ F k (l + 2 + i) + (D i - D (i + 1)) + B / (H : ℝ) := by
    have hi' := mem_range.mp hi
    have he := h.step k (l + i) (by omega)
    have hdiv : B / ((2 * M - (2 * k + (l + i)) : ℕ) : ℝ) ≤ B / (H : ℝ) :=
      div_le_div_of_nonneg_left h.cost pH (Nat.cast_le.mpr (by omega))
    dsimp only [D]
    rw [show l + 2 + i = l + (i + 1) + 1 by omega]
    rw [← Nat.add_assoc l i 1]
    linarith
  have he := sum_le_sum hstep
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at he
  have ht : ∑ i ∈ range H, (D i - D (i + 1)) = D 0 - D H :=
    sum_range_sub' D H
  rw [ht, mul_div_cancel₀ _ pH.ne'] at he
  have h1 : D 0 ≤ 0 := (h.field k _ (by omega)).2
  have h2 : -B ≤ D H := (h.field k _ (by omega)).1
  unfold window
  linarith

private lemma windows (h : PathBounds M F B C) (hH : 0 < H)
    {K : ℕ} (hK : K + H = M) (k : ℕ) (hk : k ≤ K) :
    window F H k (2 * (K - k)) + (H : ℝ) * k * C ≤
      window F H 0 (2 * K) + 2 * k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := h.window_step hH (k := k) (l := 2 * (K - (k + 1))) (by omega)
    rw [show 2 * (K - (k + 1)) + 2 = 2 * (K - k) by omega] at he
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

/-- The interpolation error consists of a boundary term and a diagonal term. -/
theorem compare (h : PathBounds M F B C) (hH : 0 < H) (hHM : H ≤ M) :
    F M 0 + (M : ℝ) * C ≤ F 0 (2 * M) + 3 * H * B + 2 * M * B / H := by
  let K := M - H
  have hK : K + H = M := by dsimp [K]; omega
  have hK' : (K : ℝ) + H = M := by exact_mod_cast hK
  have hp : 0 < (H : ℝ) := by positivity
  have hend : (H : ℝ) * (F M 0 - H * B) ≤ window F H K 0 := by
    unfold window
    conv_lhs => rw [← nsmul_eq_mul, ← card_range H, ← sum_const]
    simp only [card_range]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have hle : (i : ℝ) ≤ H := Nat.cast_le.mpr hi'.le
    have he := h.fields (k := K) (i := 0) (j := i) (by omega) (by omega)
    simp only [Nat.cast_zero, sub_zero, zero_add] at he ⊢
    linarith [h.pairs (k := K) (by omega), mul_le_mul_of_nonneg_right hle h.cost]
  have hstart : window F H 0 (2 * K) ≤ (H : ℝ) * (F 0 (2 * M) + 2 * H * B) := by
    unfold window
    conv_rhs => rw [← nsmul_eq_mul, ← card_range H, ← sum_const]
    simp only [card_range]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have he := h.fields (k := 0) (i := 2 * K + i) (j := 2 * M) (by omega) (by omega)
    have hi0 : (0 : ℝ) ≤ i := by positivity
    push_cast at he
    linarith [mul_le_mul_of_nonneg_right (show 2 * (M : ℝ) - (2 * K + i) ≤ 2 * H by linarith)
      h.cost]
  have hw := h.windows hH hK K le_rfl
  rw [Nat.sub_self, mul_zero] at hw
  apply le_of_mul_le_mul_left _ hp
  conv_rhs => rw [mul_add, mul_div_cancel₀ _ hp.ne']
  have hle : (K : ℝ) ≤ M := by linarith
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right hle h.edge) hp.le,
    mul_le_mul_of_nonneg_right hle h.cost]

end PathBounds
end Papers.arxiv_2610_40510.Interpolation
