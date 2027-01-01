module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Manji-Jung, "The real roots of the
   Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France",
   arXiv:2612.15830 (v1), https://arxiv.org/abs/2612.15830. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2612_15830.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The Chebyshev form for `y < 0` (Section 2)

* `lemma2`: for `y < 0`, `t = √(-2y)` and `x = (1 - y)/t`,
  `P_n(y) = t^n (S_n(x) - t S_{n-1}(x))`, where `S` is Mathlib's Chebyshev polynomial
  `Polynomial.Chebyshev.S` (`S_{-1} = 0`, `S_0 = 1`, `S_n = x S_{n-1} - S_{n-2}`).
* `lemma3`: for `n ≥ 1`, `P_n` has no root in `(-∞, L] ∪ [R, 0]`.
-/

public section

namespace Papers.arxiv_2612_15830

open Polynomial Polynomial.Chebyshev

/-- `P_n(0) = 1`. -/
lemma eval_PR_at_zero (n : ℕ) : (PR n).eval 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact eval_PR_zero 0
  | one => rw [eval_PR_one]; norm_num
  | more n _ ih1 => rw [eval_PR_rec, ih1]; ring

lemma eval_S_add_two (x : ℝ) (k : ℤ) :
    (S ℝ (k + 2)).eval x = x * (S ℝ (k + 1)).eval x - (S ℝ k).eval x := by
  rw [S_add_two, eval_sub, eval_mul, eval_X]

/-- The two-step recurrence for `Q_n = S_n(x) - t S_{n-1}(x)`, transported to `t^n Q_n`. -/
lemma chebForm_step {y t x : ℝ} (htx : t * x = 1 - y) (ht2 : t ^ 2 = -2 * y) (n : ℕ)
    (ih0 : (PR n).eval y =
      t ^ n * ((S ℝ n).eval x - t * (S ℝ ((n : ℤ) - 1)).eval x))
    (ih1 : (PR (n + 1)).eval y =
      t ^ (n + 1) * ((S ℝ ((n : ℤ) + 1)).eval x - t * (S ℝ n).eval x)) :
    (PR (n + 2)).eval y =
      t ^ (n + 2) * ((S ℝ ((n : ℤ) + 2)).eval x - t * (S ℝ ((n : ℤ) + 1)).eval x) := by
  have e := eval_PR_rec n y
  have rT1 := eval_S_add_two x n
  have rT0 : (S ℝ ((n : ℤ) + 1)).eval x =
      x * (S ℝ n).eval x - (S ℝ ((n : ℤ) - 1)).eval x := by
    have := eval_S_add_two x ((n : ℤ) - 1)
    rwa [show (n : ℤ) - 1 + 2 = n + 1 by ring, show (n : ℤ) - 1 + 1 = n by ring] at this
  linear_combination e + (1 - y) * ih1 + 2 * y * ih0
    - t ^ (n + 1) * ((S ℝ ((n : ℤ) + 1)).eval x - t * (S ℝ n).eval x) * htx
    + t ^ n * ((S ℝ n).eval x - t * (S ℝ ((n : ℤ) - 1)).eval x) * ht2
    - t ^ (n + 2) * rT1 + t ^ (n + 3) * rT0

/-- The Chebyshev form, for an arbitrary `t, x` with `t x = 1 - y` and `t² = -2y`. -/
lemma chebForm {y t x : ℝ} (htx : t * x = 1 - y) (ht2 : t ^ 2 = -2 * y) (n : ℕ) :
    (PR n).eval y = t ^ n * ((S ℝ n).eval x - t * (S ℝ ((n : ℤ) - 1)).eval x) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [eval_PR_zero]
    norm_num [S_zero, S_neg_one]
  | one =>
    rw [eval_PR_one]
    norm_num [S_zero, S_one]
    linear_combination -htx + ht2
  | more n ih0 ih1 =>
    push_cast at ih1
    rw [show (n : ℤ) + 1 - 1 = n by ring] at ih1
    have h := chebForm_step htx ht2 n ih0 ih1
    push_cast
    rw [h, show (n : ℤ) + 2 - 1 = n + 1 by ring]

/-- **Lemma 2.** For `y < 0` put `t = √(-2y) > 0` and `x = (1 - y)/t`. Then
`P_n(y) = t^n (S_n(x) - t S_{n-1}(x))`. -/
theorem lemma2 (n : ℕ) {y : ℝ} (hy : y < 0) :
    (PR n).eval y = √(-2 * y) ^ n * ((S ℝ n).eval ((1 - y) / √(-2 * y)) -
      √(-2 * y) * (S ℝ ((n : ℤ) - 1)).eval ((1 - y) / √(-2 * y))) := by
  have ht : 0 < √(-2 * y) := Real.sqrt_pos.mpr (by linarith)
  have ht2 : √(-2 * y) ^ 2 = -2 * y := Real.sq_sqrt (by linarith)
  exact chebForm (mul_div_cancel₀ _ ht.ne') ht2 n

/-- For `x ≥ 2`, the differences `S_k(x) - S_{k-1}(x)` are at least `1` and `S_{k-1}(x) ≥ 0`. -/
lemma S_growth {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    1 ≤ (S ℝ k).eval x - (S ℝ ((k : ℤ) - 1)).eval x ∧ 0 ≤ (S ℝ ((k : ℤ) - 1)).eval x := by
  induction k with
  | zero => norm_num [S_zero, S_neg_one]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have rT := eval_S_add_two x ((k : ℤ) - 1)
    rw [show (k : ℤ) - 1 + 2 = k + 1 by ring, show (k : ℤ) - 1 + 1 = k by ring] at rT
    have hk : 0 ≤ (S ℝ k).eval x := by linarith
    push_cast
    rw [show (k : ℤ) + 1 - 1 = k by ring, rT]
    constructor
    · nlinarith
    · exact hk

/-- `√2 ^ 2 = 2`. -/
lemma sqrt_two_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma one_lt_sqrt_two : 1 < √2 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt_two_lt_three_halves : √2 < 3 / 2 := by
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

/-- Negativity of `S_n(x) - t S_{n-1}(x)` when `x ≥ 2` and `x < t`. -/
lemma chebForm_neg {x t : ℝ} (hx : 2 ≤ x) (hxt : x < t) (m : ℕ) :
    (S ℝ ((m : ℤ) + 1)).eval x - t * (S ℝ m).eval x < 0 := by
  obtain ⟨h1, h2⟩ := S_growth hx m
  have rT := eval_S_add_two x ((m : ℤ) - 1)
  rw [show (m : ℤ) - 1 + 2 = m + 1 by ring, show (m : ℤ) - 1 + 1 = m by ring] at rT
  rw [rT]
  nlinarith

/-- Positivity of `S_n(x) - t S_{n-1}(x)` when `x ≥ 2` and `0 < t < 1`. -/
lemma chebForm_pos {x t : ℝ} (hx : 2 ≤ x) (ht : 0 < t) (ht1 : t < 1) (m : ℕ) :
    0 < (S ℝ ((m : ℤ) + 1)).eval x - t * (S ℝ m).eval x := by
  obtain ⟨h1, h2⟩ := S_growth hx (m + 1)
  obtain ⟨hm, -⟩ := S_growth hx m
  push_cast at h1 h2
  rw [show (m : ℤ) + 1 - 1 = m by ring] at h1 h2
  nlinarith

/-- No root on `(-∞, L]`. -/
lemma no_root_le_L (m : ℕ) {y : ℝ} (hy : y ≤ L) : (PR (m + 1)).eval y ≠ 0 := by
  have hs := sqrt_two_sq
  have hs1 := one_lt_sqrt_two
  set t := √(-2 * y) with ht_def
  have ht2 : t ^ 2 = -2 * y := Real.sq_sqrt (by unfold L at hy; linarith)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htL : 2 + √2 ≤ t := by
    unfold L at hy
    nlinarith
  have htpos : 0 < t := by linarith
  set x := (1 - y) / t with hx_def
  have htx : t * x = 1 - y := by rw [hx_def]; field_simp
  have hx2 : 2 ≤ x := by nlinarith
  have hxt : x < t := by nlinarith
  rw [chebForm htx ht2]
  push_cast
  rw [show (m : ℤ) + 1 - 1 = m by ring]
  exact mul_ne_zero (pow_ne_zero _ htpos.ne') (chebForm_neg hx2 hxt m).ne

/-- No root on `[R, 0)`. -/
lemma no_root_R_le (m : ℕ) {y : ℝ} (hy : R ≤ y) (hy0 : y < 0) : (PR (m + 1)).eval y ≠ 0 := by
  have hs := sqrt_two_sq
  have hs1 := one_lt_sqrt_two
  have hs2 := sqrt_two_lt_three_halves
  set t := √(-2 * y) with ht_def
  have ht2 : t ^ 2 = -2 * y := Real.sq_sqrt (by linarith)
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have htR : t ≤ 2 - √2 := by
    unfold R at hy
    nlinarith
  set x := (1 - y) / t with hx_def
  have htx : t * x = 1 - y := by rw [hx_def]; field_simp
  have hx2 : 2 ≤ x := by nlinarith
  rw [chebForm htx ht2]
  push_cast
  rw [show (m : ℤ) + 1 - 1 = m by ring]
  exact mul_ne_zero (pow_ne_zero _ htpos.ne') (chebForm_pos hx2 htpos (by linarith) m).ne'

/-- **Lemma 3.** For `n ≥ 1`, `P_n` has no root in `(-∞, L] ∪ [R, 0]`. -/
theorem lemma3 (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : y ∈ Set.Iic L ∪ Set.Icc R 0) :
    ¬ (PR n).IsRoot y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [IsRoot.def]
  rcases hy with hy | ⟨hy1, hy2⟩
  · exact no_root_le_L m hy
  · rcases hy2.lt_or_eq with hy2 | rfl
    · exact no_root_R_le m hy1 hy2
    · rw [eval_PR_at_zero]
      exact one_ne_zero

end Papers.arxiv_2612_15830
