/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An upper bound for a signed two-outcome test polynomial

The inputs are the analytic bounds on the two outcome polynomials after
rescaling the complex variable. The conclusion controls the total variation
at the two physical endpoints. No restriction on the polynomial degree is needed.
-/

open Metric

noncomputable section
namespace PhaseUpper

/-- The tensor-product loss at radius 11/32 is below the ellipse threshold. -/
theorem tensor_loss (M : ℕ) : (1 + (11 / 32 : ℝ) / M) ^ M ≤ Real.sqrt 2 := by
  have hm : -(M : ℝ) ≤ 11 / 32 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  refine (Real.one_add_div_pow_le_exp hm).trans ?_
  have hr : Real.exp (11 / 32) ≤ 1413 / 1000 := by
    have h := Real.exp_bound' (x := 11 / 32) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  exact hr.trans (Real.le_sqrt_of_sq_le (by norm_num))

/-- The focal inequality implies the Cartesian inequality. -/
theorem ellipse_cartesian (z : ℂ)
    (hz : ‖z + 1‖ + ‖z - 1‖ ≤ 2 * Real.sqrt 2) :
    z.re ^ 2 + 2 * z.im ^ 2 ≤ 2 := by
  have h₁ : ‖z + 1‖ ^ 2 = ‖z‖ ^ 2 + 1 + 2 * z.re := by
    simp [Complex.sq_norm, Complex.normSq_add]
  have h₂ : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
    simp [Complex.sq_norm, Complex.normSq_sub]
  have hs := pow_le_pow_left₀ (by positivity) hz 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hs
  have hp : ‖z + 1‖ * ‖z - 1‖ ≤ 3 - ‖z‖ ^ 2 := by linarith
  have hp2 := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow, h₁, h₂] at hp2
  have hh : 2 * ‖z‖ ^ 2 - z.re ^ 2 ≤ 2 := by linarith
  rw [Complex.sq_norm, Complex.normSq_apply] at hh
  linarith

/-- A cubic suffices in place of the conformal map from the ellipse to the disk. -/
def flatten (z : ℂ) : ℂ := z - z ^ 3 / 12

private theorem flatten_sq (z : ℂ) :
    ‖flatten z‖ ^ 2 =
      ‖z‖ ^ 2 * (1 - (z.re ^ 2 - z.im ^ 2) / 6 + (‖z‖ ^ 2) ^ 2 / 144) := by
  rw [show flatten z = z * (1 - z ^ 2 / 12) by unfold flatten; ring,
    norm_mul, mul_pow]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply]
  norm_num [Complex.div_re, Complex.div_im, pow_two]
  ring

/-- An explicit closed disk containing the cubic image of the whole ellipse. -/
theorem flatten_ellipse (z : ℂ) (hz : ‖z + 1‖ + ‖z - 1‖ ≤ 2 * Real.sqrt 2) :
    ‖flatten z‖ ≤ 77 / 64 := by
  have h := ellipse_cartesian z hz
  have hh : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have ht : ‖z‖ ^ 2 ≤ 2 := by linarith [sq_nonneg z.im]
  have hx : 3 * ‖z‖ ^ 2 - 4 ≤ z.re ^ 2 - z.im ^ 2 := by linarith
  have h₀ := sq_nonneg ‖z‖
  have hc := pow_le_pow_left₀ h₀ ht 3
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [flatten_sq]
  linarith only [mul_le_mul_of_nonneg_left hx h₀, hc, sq_nonneg (‖z‖ ^ 2 - 5 / 3)]

/-- The cubic loses at most a factor 11/12 on the unit disk. -/
theorem flatten_ge (z : ℂ) (hz : ‖z‖ ≤ 1) :
    11 / 12 * ‖z‖ ≤ ‖flatten z‖ := by
  refine le_trans ?_ (norm_sub_norm_le z (z ^ 3 / 12))
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (norm_nonneg z)
  linarith

/-- The odd projection keeps the two focal distances bounded in sum. -/
theorem ellipse_odd (z w : ℂ)
    (hz : ‖z + 1‖ + ‖z - 1‖ ≤ 2 * Real.sqrt 2)
    (hw : ‖w + 1‖ + ‖w - 1‖ ≤ 2 * Real.sqrt 2) :
    ‖(z - w) / 2 + 1‖ + ‖(z - w) / 2 - 1‖ ≤ 2 * Real.sqrt 2 := by
  rw [show (z - w) / 2 + 1 = ((z + 1) - (w - 1)) / 2 by ring,
    show (z - w) / 2 - 1 = ((z - 1) - (w + 1)) / 2 by ring,
    norm_div, norm_div, Complex.norm_ofNat]
  linarith [norm_sub_le (z + 1) (w - 1), norm_sub_le (z - 1) (w + 1)]

/-- Apply Schwarz's lemma to the cubic of a holomorphic map vanishing at zero. -/
theorem ellipse_schwarz (g : ℂ → ℂ) (dg : Differentiable ℂ g) (hg : g 0 = 0)
    (hell : ∀ z, ‖z‖ < 1 → ‖g z + 1‖ + ‖g z - 1‖ ≤ 2 * Real.sqrt 2)
    {w : ℂ} (hw : ‖w‖ < 1) (hunit : ‖g w‖ ≤ 1) :
    ‖g w‖ ≤ 21 / 16 * ‖w‖ := by
  have hd : Differentiable ℂ (fun z => flatten (g z)) :=
    dg.sub ((dg.pow 3).div_const 12)
  have hzero : flatten (g 0) = 0 := by simp [hg, flatten]
  have hmaps : Set.MapsTo (fun z => flatten (g z)) (ball 0 1)
      (closedBall (flatten (g 0)) (77 / 64)) := by
    rw [hzero]
    exact fun z hz => mem_closedBall_zero_iff.mpr
      (flatten_ellipse _ (hell z (mem_ball_zero_iff.mp hz)))
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hmaps
    (mem_ball_zero_iff.mpr hw)
  simp only [hzero, dist_zero_right, div_one] at hh
  linarith only [hh, flatten_ge (g w) hunit]

/-- A holomorphic signed test at opposite arguments. The normalization of the
physical endpoint bias is the only condition needed beyond the disk estimate. -/
theorem signed_bound (p : ℂ → ℂ) (dp : Differentiable ℂ p)
    (hell : ∀ z, ‖z‖ < 1 → ‖p z + 1‖ + ‖p z - 1‖ ≤ 2 * Real.sqrt 2)
    (κ : ℝ) (hk : 0 ≤ κ)
    (hunit : ‖(p ((κ : ℂ) / 2) - p (-((κ : ℂ) / 2))) / 2‖ ≤ 1) :
    ‖(p ((κ : ℂ) / 2) - p (-((κ : ℂ) / 2))) / 2‖ ≤ 21 / 32 * κ := by
  by_cases he : κ < 2
  · let g := fun z : ℂ => (p z - p (-z)) / 2
    have dg : Differentiable ℂ g := (dp.sub (dp.comp differentiable_id.neg)).div_const 2
    have hg : g 0 = 0 := by simp [g]
    have hh : ∀ z, ‖z‖ < 1 → ‖g z + 1‖ + ‖g z - 1‖ ≤ 2 * Real.sqrt 2 :=
      fun z hz => ellipse_odd _ _ (hell z hz) (hell (-z) (by simpa))
    have hn : ‖(κ : ℂ) / 2‖ = κ / 2 := by
      rw [norm_div, Complex.norm_of_nonneg hk, Complex.norm_ofNat]
    have hw : ‖(κ : ℂ) / 2‖ < 1 := by rw [hn]; linarith
    have hr := ellipse_schwarz g dg hg hh hw hunit
    rw [hn] at hr
    exact hr.trans_eq (by ring)
  · linarith only [he, hunit]

/-- The polynomial form of the signed upper bound, with both constants. -/
theorem signed_polynomial (p : Polynomial ℂ)
    (hell : ∀ z, ‖z‖ < 1 → ‖p.eval z + 1‖ + ‖p.eval z - 1‖ ≤ 2 * Real.sqrt 2)
    (κ : ℝ) (hk : 0 ≤ κ)
    (hunit : ‖(p.eval ((κ : ℂ) / 2) - p.eval (-((κ : ℂ) / 2))) / 2‖ ≤ 1) :
    ‖(p.eval ((κ : ℂ) / 2) - p.eval (-((κ : ℂ) / 2))) / 2‖ ≤ 21 / 32 * κ ∧
    ‖(p.eval ((κ : ℂ) / 2) - p.eval (-((κ : ℂ) / 2))) / 2‖ ≤ 2 / 3 * min κ (3 / 2) := by
  have h := signed_bound _ p.differentiable hell κ hk hunit
  refine ⟨h, ?_⟩
  rcases le_total κ (3 / 2) with hκ | hκ
  · rw [min_eq_left hκ]; linarith
  · rw [min_eq_right hκ]; linarith

/-- Two outcome polynomials with the tensorized disk estimate give a signed
polynomial on the ellipse. -/
theorem outcomes_ellipse (M : ℕ) (A B : Polynomial ℂ)
    (hsum : ∀ z, A.eval z + B.eval z = 1)
    (hloss : ∀ z, ‖z‖ < 1 → ‖A.eval z‖ + ‖B.eval z‖ ≤ (1 + (11 / 32 : ℝ) / M) ^ M)
    (z : ℂ) (hz : ‖z‖ < 1) :
    ‖(A - B).eval z + 1‖ + ‖(A - B).eval z - 1‖ ≤ 2 * Real.sqrt 2 := by
  have h₁ : (A - B).eval z + 1 = 2 * A.eval z := by
    rw [Polynomial.eval_sub, ← hsum z]; ring
  have h₂ : (A - B).eval z - 1 = -(2 * B.eval z) := by
    rw [Polynomial.eval_sub, ← hsum z]; ring
  rw [h₁, h₂, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat]
  linarith only [hloss z hz, tensor_loss M]

/-- The two-outcome polynomial estimate. The tester acceptance probabilities are
`q₀` and `q₁` at the two endpoints, so their absolute difference is TV. -/
theorem outcome_polynomials (M : ℕ) (A B : Polynomial ℂ)
    (hsum : ∀ z, A.eval z + B.eval z = 1)
    (hloss : ∀ z, ‖z‖ < 1 → ‖A.eval z‖ + ‖B.eval z‖ ≤ (1 + (11 / 32 : ℝ) / M) ^ M)
    (κ : ℝ) (hk : 0 ≤ κ) (q₀ q₁ : ℝ)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (he₀ : A.eval (-((κ : ℂ) / 2)) = q₀) (he₁ : A.eval ((κ : ℂ) / 2) = q₁) :
    |q₁ - q₀| ≤ 21 / 32 * κ ∧ |q₁ - q₀| ≤ 2 / 3 * min κ (3 / 2) := by
  have he (z : ℂ) : (A - B).eval z = 2 * A.eval z - 1 := by
    rw [Polynomial.eval_sub, ← hsum z]; ring
  have hid : ‖((A - B).eval ((κ : ℂ) / 2) - (A - B).eval (-((κ : ℂ) / 2))) / 2‖ =
      |q₁ - q₀| := by
    rw [he, he, he₀, he₁]
    rw [show (2 * (q₁ : ℂ) - 1 - (2 * (q₀ : ℂ) - 1)) / 2 = ((q₁ - q₀ : ℝ) : ℂ)
      by rw [Complex.ofReal_sub]; ring, Complex.norm_real, Real.norm_eq_abs]
  have hp := signed_polynomial (A - B) (outcomes_ellipse M A B hsum hloss) κ hk
  rw [hid] at hp
  exact hp (abs_le.mpr ⟨by linarith [hq₀.2, hq₁.1], by linarith [hq₀.1, hq₁.2]⟩)


end PhaseUpper

end

end Papers.quantum_learning_and_measurement
