/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeTruncationGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # The dyadic radius grid for the Schur count in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.EdgeRadiusGrid

open Filter

/-- All radii of an edge grid lie between its first and last radii. -/
theorem radius_bounds {η R₀ b : ℝ} (G : EdgeRadiusGrid η R₀ b) (j : Fin (G.steps+1)) :
    η ≤ G.radius j ∧ G.radius j ≤ R₀ := by
  simpa only [G.first_eq, G.last_eq] using
    And.intro (G.monotone (Fin.zero_le j)) (G.monotone (Fin.le_last j))

/-- Double the radius starting at η, stopping as soon as R₀ is reached.
The last radius is clipped to R₀. -/
noncomputable def dyadic {η R₀ : ℝ} (hη : 0 < η) (hlo : η ≤ R₀) : EdgeRadiusGrid η R₀ 2 where
  steps := Nat.clog 2 ⌈R₀/η⌉₊
  radius j := min ((2:ℝ)^j.val * η) R₀
  first_eq := by simp [min_eq_left hlo]
  last_eq := by
    apply min_eq_right
    apply (div_le_iff₀ hη).mp
    refine (Nat.le_ceil (R₀/η)).trans ?_
    exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) ⌈R₀/η⌉₊
  monotone := by
    intro i j hij
    exact min_le_min (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hij) hη.le) le_rfl
  one_le := by norm_num
  step_le j := by
    change min ((2:ℝ)^(j.val+1)*η) R₀ ≤ 2 * min ((2:ℝ)^j.val*η) R₀
    rcases le_total ((2:ℝ)^j.val*η) R₀ with h | h
    · rw [min_eq_left h, pow_succ]
      exact (min_le_left _ _).trans_eq (by ring)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith)

/-- A scale ratio R₀/η ≤ n needs at most ⌈log₂ n⌉ doublings. -/
theorem dyadic_steps_le_clog {η R₀ : ℝ} (hη : 0 < η) (hlo : η ≤ R₀) {n : ℕ}
    (h : R₀ ≤ (n : ℝ)*η) : (dyadic hη hlo).steps ≤ Nat.clog 2 n :=
  Nat.clog_mono_right 2 (Nat.ceil_le.mpr ((div_le_iff₀ hη).mpr h))

/-- On the admissible scales the number of doublings is eventually at most ⌈log₂ n⌉. -/
theorem dyadic_steps_le_clog_eventually {η : ℕ → ℝ} {R₀ C a : ℝ} (hη : ∀ n, 0 < η n)
    (hlo : ∀ n, η n ≤ R₀) (hC : 0 < C) (ha : 0 < a)
    (hscale : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1+a) ≤ C*η n) :
    ∀ᶠ n : ℕ in atTop, (dyadic (hη n) (hlo n)).steps ≤ Nat.clog 2 n := by
  have hlim : Tendsto (fun n : ℕ ↦ (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [hscale, hlim.eventually_ge_atTop (C*R₀), eventually_gt_atTop (0:ℕ)]
    with n hs hbig hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hpow : (n:ℝ)^a = (n:ℝ)*(n:ℝ)^(-1+a) := by
    conv_lhs => rw [show a = 1+(-1+a) by ring, Real.rpow_add hn', Real.rpow_one]
  have hr : R₀ ≤ (n:ℝ)*η n := by
    apply (mul_le_mul_iff_right₀ hC).mp
    rw [hpow] at hbig
    calc C*R₀ ≤ (n:ℝ)*(n:ℝ)^(-1+a) := hbig
         _ ≤ (n:ℝ)*(C*η n) := mul_le_mul_of_nonneg_left hs hn'.le
         _ = C*((n:ℝ)*η n) := by ring
  exact dyadic_steps_le_clog (hη n) (hlo n) hr

/-- The dyadic grid has at most n radii eventually, a bound sufficient for the union bound. -/
theorem dyadic_card_le_eventually {η : ℕ → ℝ} {R₀ C a : ℝ} (hη : ∀ n, 0 < η n)
    (hlo : ∀ n, η n ≤ R₀) (hC : 0 < C) (ha : 0 < a)
    (hscale : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1+a) ≤ C*η n) :
    ∀ᶠ n : ℕ in atTop, (dyadic (hη n) (hlo n)).steps + 1 ≤ n := by
  filter_upwards [dyadic_steps_le_clog_eventually hη hlo hC ha hscale,
    eventually_gt_atTop (0:ℕ)] with n hsteps hn
  cases n with
  | zero => omega
  | succ k => exact Nat.succ_le_succ (hsteps.trans (Nat.clog_le_of_le_pow k.lt_two_pow_self))

end Papers.arxiv_2612_50207.EdgeRadiusGrid
