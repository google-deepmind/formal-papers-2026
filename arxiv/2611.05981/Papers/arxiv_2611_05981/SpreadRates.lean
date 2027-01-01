module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential parameters for the disagreement exploration

These estimates keep the constant in the proof of Lemma 7.7(i). The tilt decreases
by a fixed factor at each update of the coupled chains.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

noncomputable section

variable {k n m : ℕ}

/-- The constant `C_k = 2^(k+4) k²` in Lemma 7.7(i). -/
@[expose] def scale (k : ℕ) : ℝ := 16 * 2 ^ k * (k : ℝ) ^ 2

theorem scale_lower (hk : 1 ≤ k) : 16 * (k : ℝ) ≤ scale k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold scale
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_self_pow₀ hk' (by decide : (2 : ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))) (by norm_num)

theorem scale_pos (hk : 1 ≤ k) : 0 < scale k := by
  unfold scale
  positivity

/-- The time-dependent tilt, evaluated for positive widths and sample sizes. -/
@[expose] def tilt (k n t : ℕ) : ℝ :=
  if 1 ≤ k ∧ 1 ≤ n then 1 / (scale k * Real.exp (scale k * t / n)) else 0

theorem tilt_pos (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) : 0 < tilt k n t := by
  rw [tilt, ite_eq_left ⟨hk, hn⟩]
  have := scale_pos hk
  positivity

theorem tilt_le (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) : tilt k n t ≤ 1 / scale k := by
  rw [tilt, ite_eq_left ⟨hk, hn⟩]
  have hs := scale_pos hk
  exact one_div_le_one_div_of_le hs (le_mul_of_one_le_right hs.le
    (Real.one_le_exp (by positivity)))

theorem tilt_zero (hk : 1 ≤ k) (hn : 1 ≤ n) : tilt k n 0 = 1 / scale k := by
  simp [tilt, hk, hn]

theorem tilt_decay (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) :
    tilt k n (t + 1) * (1 + scale k / n) ≤ tilt k n t := by
  have hd : tilt k n (t + 1) * Real.exp (scale k / n) = tilt k n t := by
    simp only [tilt, ite_eq_left (And.intro hk hn), Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_div, Real.exp_add]
    have := scale_pos hk
    field_simp
  exact (mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (scale k / n))
    (tilt_pos hk hn (t + 1)).le).trans_eq hd

private theorem small_exp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h : x < 1 := by linarith
  apply (Real.exp_bound_div_one_sub_of_interval hx h).trans
  rw [div_le_iff₀ (sub_pos.mpr h)]
  nlinarith

private theorem small_rate (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / scale k) :
    2 ^ k * (k : ℝ) * (Real.exp (k * a) - 1) ≤ scale k * a / 8 := by
  have hs := (le_div_iff₀ (scale_pos hk)).mp ha'
  have hka : (k : ℝ) * a ≤ 1 / 2 := by
    nlinarith only [hs, mul_le_mul_of_nonneg_right (scale_lower hk) ha]
  have h := small_exp (by positivity) hka
  calc
    _ ≤ 2 ^ k * (k : ℝ) * (2 * (k * a)) := by gcongr; linarith
    _ = _ := by unfold scale; ring

theorem initial_rate (hk : 1 ≤ k) :
    1 / scale k + 2 ^ k * (k : ℝ) * (Real.exp (k * (1 / scale k)) - 1) ≤ 1 := by
  have hs := scale_pos hk
  have h := small_rate hk (by positivity) (le_refl (1 / scale k))
  rw [mul_one_div (scale k), div_self hs.ne'] at h
  have h' : 1 / scale k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [scale_lower hk, show (1 : ℝ) ≤ k by exact_mod_cast hk])
  linarith

/-- The cost of exposing new clauses at one vertex is linear in the tilt. -/
theorem update_rate (hk : 1 ≤ k) (hn : 1 ≤ n) (hm : m ≤ 2 ^ k * n)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / scale k) :
    (1 + (Real.exp (k * a) - 1) * (2 * k / (n : ℝ))) ^ m ≤ 1 + scale k * a := by
  let x := Real.exp (k * a) - 1
  have hx : 0 ≤ x := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hm' : (m : ℝ) ≤ 2 ^ k * (n : ℝ) := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by positivity
  have h : m * (x * (2 * k / (n : ℝ))) ≤ scale k * a / 4 := by
    calc
      _ ≤ (2 ^ k * (n : ℝ)) * (x * (2 * k / (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = 2 * (2 ^ k * (k : ℝ) * x) := by field_simp
      _ ≤ _ := by unfold x; linarith [small_rate hk ha ha']
  have hs := scale_pos hk
  have h₁ := (le_div_iff₀ hs).mp ha'
  calc
    _ ≤ Real.exp (x * (2 * k / (n : ℝ))) ^ m := by
      apply pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hx (by positivity)))
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ Real.exp (scale k * a / 4) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr h
    _ ≤ _ := (small_exp (by positivity) (by linarith)).trans (by nlinarith)

end

end

end Papers.arxiv_2611_05981.Spread
