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

public import Papers.quantum_learning_and_measurement.DustPolarizations
public import Papers.quantum_learning_and_measurement.DustDisplacement
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The magnitude of a weighted impulse under a bounded drift
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

open MeasureTheory

theorem constant_kernel (t : ℝ) : (∫ s in (0:ℝ)..t, t-s) = t^2/2 := by
  rw [intervalIntegral.integral_sub (f := fun _ => t) (g := fun s : ℝ => s) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
  simp only [smul_eq_mul]
  ring

theorem drift_kernel (t L : ℝ) : (∫ s in (0:ℝ)..t, (t-s)*(L*s)) = L*t^3/6 := by
  have he : (fun s : ℝ => (t-s)*(L*s)) = fun s => t*L*s-L*s^2 := by funext s; ring
  rw [he,intervalIntegral.integral_sub (f := fun s => t*L*s) (g := fun s => L*s^2)
    ((by fun_prop : Continuous (fun s => t*L*s)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s => L*s^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id,integral_pow]
  norm_num
  ring

theorem shear_ceiling {E : ℝ → ℂ} {A t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ‖E s‖ ≤ A) : ‖shear E t‖ ≤ t^2/2*A := by
  have he : (∫ s in (0:ℝ)..t, (t-s)*A) = t^2/2*A := by
    rw [intervalIntegral.integral_mul_const,constant_kernel]
  rw [← he,shear]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _
    ((by fun_prop : Continuous (fun s : ℝ => (t-s)*A)).intervalIntegrable _ _)
  filter_upwards with s hs
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  exact mul_le_mul_of_nonneg_left (h s (Ioc_subset_Icc_self hs)) (sub_nonneg.mpr hs.2)

theorem shear_drift {E : ℝ → ℂ} {L t : ℝ} (ht : 0 ≤ t) (hE : Continuous E)
    (hd : ∀ s ∈ Icc 0 t, ‖E s - E 0‖ ≤ L * s) :
    ‖shear E t - (t^2/2) • E 0‖ ≤ L*t^3/6 := by
  rw [shear,← constant_kernel t,← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun s : ℝ => (t-s) • E s)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun s : ℝ => (t-s) • E 0)).intervalIntegrable _ _),
    ← drift_kernel t L]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _
    ((by fun_prop : Continuous (fun s : ℝ => (t-s)*(L*s))).intervalIntegrable _ _)
  filter_upwards with s hs
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  exact mul_le_mul_of_nonneg_left (hd s (Ioc_subset_Icc_self hs)) (sub_nonneg.mpr hs.2)

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
