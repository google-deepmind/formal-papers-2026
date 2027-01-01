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

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Differentiating the angular transform

For any finite probability weight on the unit interval, the generalized
Stieltjes transform determines its moments by repeated differentiation.
-/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace QuantumLearning.Block.Learn

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {s x : ℝ} {a b n : ℕ}

/-- Almost every point lies in the closed unit interval. -/
def OnUnit (μ : Measure ℝ) : Prop := ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1

/-- Rational integrand for the repeated derivatives of the Stieltjes transform. -/
def kernel (b n : ℕ) (s x : ℝ) := x^n * (1 - s*x)⁻¹^(b+n)

theorem kernel_measurable (b n : ℕ) (s : ℝ) : Measurable (kernel b n s) := by
  unfold kernel
  fun_prop

theorem shift_lb (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs : s < 1 / 4) : 1 / 2 ≤ 1 - s * x := by
  have h := mul_le_mul hs.le hx.2 hx.1 (by norm_num)
  linarith

theorem kernel_bound (b n : ℕ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs : s < 1 / 4) :
    ‖kernel b n s x‖ ≤ 2^(b+n) := by
  have hp : 0 < 1-s*x := by linarith [shift_lb hx hs]
  have hi : (1-s*x)⁻¹ ≤ 2 := (inv_le_comm₀ hp (by norm_num)).mpr (by
    rw [← one_div]; exact shift_lb hx hs)
  have hx' := hx.1
  rw [kernel, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hx.1 hx.2)).trans
    (pow_le_pow_left₀ (by positivity) hi _)

theorem kernel_int (hu : OnUnit μ) (b n : ℕ) (hs : s < 1 / 4) :
    Integrable (kernel b n s) μ :=
  Integrable.of_bound (kernel_measurable _ _ _).aestronglyMeasurable _ <|
    hu.mono fun _ hx => kernel_bound b n hx hs

theorem kernel_diff (b n : ℕ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs : s < 1 / 4) :
    HasDerivAt (fun y => kernel b n y x)
      (↑(b+n:ℕ) * kernel b (n+1) s x) s := by
  have h : 1-s*x ≠ 0 := by linarith [shift_lb hx hs]
  have hd := ((((hasDerivAt_id' s).mul_const x).const_sub 1).inv h).pow (b+n)
  unfold kernel
  convert hd.const_mul (x^n) using 1
  rw [← Nat.add_assoc b n 1]
  generalize b+n = k
  cases k with
  | zero => simp
  | succ k =>
    simp only [Pi.inv_apply, Nat.succ_sub_one]
    rw [pow_succ (1-s*x)⁻¹ (k+1), pow_succ (1-s*x)⁻¹ k, pow_succ x n,
      div_eq_mul_inv, ← inv_pow]
    ring

theorem kernel_derivative (hu : OnUnit μ) (b n : ℕ) (hs : s < 1 / 4) :
    HasDerivAt (fun y => ∫ x, kernel b n y x ∂μ)
      (↑(b+n:ℕ) * ∫ x, kernel b (n+1) s x ∂μ) s := by
  let F' := fun u y => (↑(b+n:ℕ) : ℝ) * kernel b (n+1) u y
  have hm : AEStronglyMeasurable (F' s) μ :=
    (measurable_const.mul (kernel_measurable _ _ _)).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ∀ u ∈ Set.Iio (1/4 : ℝ), ‖F' u x‖ ≤
      (↑(b+n:ℕ):ℝ) * 2^(b+(n+1)) := by
    apply hu.mono
    intro x hx u hu'
    unfold F'
    rw [norm_mul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left (kernel_bound b (n+1) hx hu') (by positivity)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel b n) (F' := F') (bound := fun _ => (↑(b+n:ℕ):ℝ) * 2^(b+(n+1)))
    (Iio_mem_nhds hs) (Eventually.of_forall fun _ => (kernel_measurable _ _ _).aestronglyMeasurable)
    (kernel_int hu b n hs) hm hb (integrable_const _) (hu.mono fun _ hx _ hy =>
      kernel_diff b n hx hy)
  rw [← integral_const_mul]
  exact hd.2


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
