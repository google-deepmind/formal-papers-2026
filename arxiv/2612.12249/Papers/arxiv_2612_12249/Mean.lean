/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Cusick's Sum-of-Digits
   Inequality Characterizes Base Two", arXiv:2612.12249 (v1), https://arxiv.org/abs/2612.12249.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2612_12249.MuOne
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-!
# The measures `μ_t` have mean zero

Section 1 of arXiv:2612.12249v1 states (as "rather easy to show") that
`E[μ_t^{(b)}] = ∑_{d ∈ ℤ} d · μ_t^{(b)}(d) = 0` for `b ≥ 2`, `t ∈ ℕ`, and Section 2 remarks that
Eq. (2.2) shows how the mean-zero property is inherited. We prove the first moment is
absolutely summable (`summable_moment`) and vanishes (`tsum_moment`).
-/

public section

namespace Papers.arxiv_2612_12249

variable {b : ℕ}

/-- First moments of a shifted mass function are summable. -/
theorem summable_moment_comp_add {f : ℤ → ℝ} (hm : Summable fun d : ℤ => (d : ℝ) * f d)
    (hf : Summable f) (k : ℤ) : Summable fun d : ℤ => (d : ℝ) * f (d + k) :=
  ((summable_comp_add hm k).sub ((summable_comp_add hf k).mul_left (k : ℝ))).congr fun d => by
    push_cast
    ring

/-- `∑_d d · f(d + k) = ∑_d d · f(d) - k · ∑_d f(d)`. -/
theorem tsum_moment_comp_add {f : ℤ → ℝ} (hm : Summable fun d : ℤ => (d : ℝ) * f d)
    (hf : Summable f) (k : ℤ) :
    ∑' d : ℤ, (d : ℝ) * f (d + k) = ∑' d : ℤ, (d : ℝ) * f d - k * ∑' d, f d := by
  have e : ∀ d : ℤ, (d : ℝ) * f (d + k) = ((d + k : ℤ) : ℝ) * f (d + k) - k * f (d + k) :=
    fun d => by
      push_cast
      ring
  have h := tsum_comp_add (fun d : ℤ => (d : ℝ) * f d) k
  beta_reduce at h
  rw [tsum_congr e, (summable_comp_add hm k).tsum_sub ((summable_comp_add hf k).mul_left (k : ℝ)),
    tsum_mul_left, h, tsum_comp_add f k]

/-- `d ↦ d · μ_0(d)` vanishes identically. -/
theorem moment_zero (hb : 2 ≤ b) : (fun d : ℤ => (d : ℝ) * mu b 0 d) = fun _ => 0 := by
  funext d
  rw [mu_zero hb, dirac]
  split_ifs with h
  · rw [h, Int.cast_zero, zero_mul]
  · rw [mul_zero]

/-- The atoms `j ↦ 1 - (b - 1)j` of `μ_1` are distinct. -/
theorem injective_atom (hb : 2 ≤ b) : Function.Injective fun j : ℕ => 1 - ((b : ℤ) - 1) * j := by
  intro i j h
  have hb1 : ((b : ℤ) - 1) ≠ 0 := by omega
  have e : ((b : ℤ) - 1) * i = ((b : ℤ) - 1) * j := by linarith
  exact_mod_cast mul_left_cancel₀ hb1 e

/-- The first moment of `μ_1` along its atoms, as a combination of geometric series. -/
theorem summable_moment_one_atoms (hb : 2 ≤ b) :
    Summable fun j : ℕ => ((1 - ((b : ℤ) - 1) * j : ℤ) : ℝ) * mu b 1 (1 - ((b : ℤ) - 1) * j) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have h0 : (0 : ℝ) ≤ 1 / b := by positivity
  have h1 : (1 : ℝ) / b < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hn : ‖(1 : ℝ) / b‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  refine (((summable_geometric_of_lt_one h0 h1).mul_left (((b : ℝ) - 1) / b)).sub
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (((b : ℝ) - 1) ^ 2 / b))).congr
    fun j => ?_
  rw [mu_one_apply hb, one_div_pow]
  push_cast
  field_simp
  ring

/-- The first moment of `μ_1` is absolutely summable. -/
theorem summable_moment_one (hb : 2 ≤ b) : Summable fun d : ℤ => (d : ℝ) * mu b 1 d := by
  refine ((injective_atom hb).summable_iff fun d hd => ?_).mp (summable_moment_one_atoms hb)
  rw [mu_one_of_ne hb fun j hj => hd ⟨j, hj.symm⟩, mul_zero]

/-- The first moment of `μ_t` is absolutely summable, so `E[μ_t]` is well defined. -/
theorem summable_moment (hb : 2 ≤ b) (t : ℕ) : Summable fun d : ℤ => (d : ℝ) * mu b t d := by
  refine rec_induction (P := fun t => Summable fun d : ℤ => (d : ℝ) * mu b t d) hb ?_
    (summable_moment_one hb) (fun t ht => ?_) (fun t r _ hr h₁ h₂ => ?_) t
  · rw [moment_zero hb]
    exact summable_zero
  · rw [Nat.mul_comm, mu_mul_base hb]
    exact ht
  · have e : (fun d : ℤ => (d : ℝ) * mu b (t * b + r) d) = fun d : ℤ =>
        ((b : ℝ) - r) / b * ((d : ℝ) * mu b t (d + -r)) +
          r / b * ((d : ℝ) * mu b (t + 1) (d + (b - r))) := by
      funext d
      rw [mu_rec_add hb t hr]
      ring
    rw [e]
    exact ((summable_moment_comp_add h₁ (summable_mu hb t) _).mul_left _).add
      ((summable_moment_comp_add h₂ (summable_mu hb (t + 1)) _).mul_left _)

/-- Summing `d ·` Eq. (2.2) over `d ∈ ℤ`: the means obey the same recursion as the masses. -/
theorem tsum_moment_rec (hb : 2 ≤ b) (t : ℕ) {r : ℕ} (hr : r < b) :
    ∑' d : ℤ, (d : ℝ) * mu b (t * b + r) d =
      ((b : ℝ) - r) / b * ∑' d : ℤ, (d : ℝ) * mu b t d +
        r / b * ∑' d : ℤ, (d : ℝ) * mu b (t + 1) d := by
  have hm₁ := summable_moment hb t
  have hm₂ := summable_moment hb (t + 1)
  have e : ∀ d : ℤ, (d : ℝ) * mu b (t * b + r) d =
      ((b : ℝ) - r) / b * ((d : ℝ) * mu b t (d + -r)) +
        r / b * ((d : ℝ) * mu b (t + 1) (d + (b - r))) := fun d => by
    rw [mu_rec_add hb t hr]
    ring
  rw [tsum_congr e, ((summable_moment_comp_add hm₁ (summable_mu hb t) _).mul_left _).tsum_add
    ((summable_moment_comp_add hm₂ (summable_mu hb (t + 1)) _).mul_left _), tsum_mul_left,
    tsum_mul_left, tsum_moment_comp_add hm₁ (summable_mu hb t),
    tsum_moment_comp_add hm₂ (summable_mu hb (t + 1)), tsum_mu hb, tsum_mu hb]
  push_cast
  ring

/-- Section 1: `E[μ_t^{(b)}] = ∑_{d ∈ ℤ} d · μ_t^{(b)}(d) = 0` for `b ≥ 2`, `t ∈ ℕ`. -/
theorem tsum_moment (hb : 2 ≤ b) (t : ℕ) : ∑' d : ℤ, (d : ℝ) * mu b t d = 0 := by
  refine eq_of_rec hb (F := fun t => ∑' d : ℤ, (d : ℝ) * mu b t d) ?_
    (fun t _ hr => tsum_moment_rec hb t hr) t
  rw [moment_zero hb, tsum_zero]

end Papers.arxiv_2612_12249
