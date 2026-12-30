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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorCube

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}

open Real

theorem wave_mgf (hh : 0 < h) (s : ℝ) :
    (∫ t in Icc (-h) h, wave h t ^ 2 * exp (s*t)) ≤ exp ((s*h)^2/2) := by
  let f := fun t => wave h t ^ 2 * exp (s*t)
  have hf : Continuous f := ((wave_smooth h).continuous.pow 2).mul
    ((continuous_const.mul continuous_id').rexp)
  have hsymm : (∫ t in Icc (-h) h, f (-t)) = (∫ t in Icc (-h) h, f t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hh.le),
      intervalIntegral.integral_comp_neg, neg_neg, intervalIntegral.integral_of_le (neg_le_self
          hh.le),
      integral_Icc_eq_integral_Ioc]
  have hi (g : ℝ → ℝ) (hg : Continuous g) : IntegrableOn g (Icc (-h) h) :=
    hg.continuousOn.integrableOn_Icc
  have hle (t : ℝ) (ht : t ∈ Icc (-h) h) :
      f t + f (-t) ≤ 2 * wave h t ^ 2 * exp ((s*h)^2/2) := by
    have hs : cosh (s*t) ≤ exp ((s*h)^2/2) :=
      (cosh_le_cosh.mpr (by
        rw [abs_mul, abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _))).trans
          (cosh_le_exp_half_sq _)
    rw [cosh_eq] at hs
    unfold f
    rw [wave_even,mul_neg]
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (wave h t))]
  have he := setIntegral_mono_on ((hi f hf).add (hi _ (hf.comp continuous_neg)))
    (hi _ ((continuous_const.mul ((wave_smooth h).continuous.pow 2)).mul continuous_const))
      measurableSet_Icc hle
  simp only [Pi.add_apply,Function.comp_apply,Pi.mul_apply,Pi.pow_apply] at he
  rw [integral_add (hi _ hf) (hi (fun t => f (-t)) (hf.comp continuous_neg)), hsymm,
    integral_mul_const, integral_const_mul, wave_integral hh] at he
  change (∫ t in Icc (-h) h, f t) ≤ _
  linarith

omit [DecidableEq κ] in
theorem linear_mgf (hh : 0 < h) (s : ℝ) (a : κ → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) :
    (∫ x in box κ h, root h x ^ 2 * exp (s * ∑ i, a i * x i)) ≤
      exp ((s*h)^2/2) := by
  have he (x : κ → ℝ) : root h x ^ 2 * exp (s * ∑ i, a i * x i) =
      ∏ i, wave h (x i) ^ 2 * exp ((s * a i) * x i) := by
    simp only [root, Finset.prod_mul_distrib,Finset.prod_pow,← Real.exp_sum,Finset.mul_sum,
        mul_assoc]
  simp only [he]
  rw [box_prod (fun i t => wave h t ^ 2 * exp (s * a i * t))]
  refine (Finset.prod_le_prod₀ (f := fun i => ∫ t in Icc (-h) h, wave h t ^ 2 * exp (s*a i*t))
    (fun _ _ => integral_nonneg (fun _ => by positivity))
    (fun i _ => wave_mgf hh (s * a i))).trans ?_
  rw [← Real.exp_sum]
  apply exp_le_exp.mpr
  calc
    _ = (s*h)^2/2 * ∑ i, a i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ha

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
