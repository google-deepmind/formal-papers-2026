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

public import Papers.quantum_learning_and_measurement.DustFocusing

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From a continuous tide to the position of a pair released from rest
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

/-- Fields of `Run` for from a continuous tide to the position of a pair released from rest: `E`,
`T`, `A`, `ok`, `tiny`. -/
structure Run where
  /-- `Run.E` has type `ℝ → ℂ`. -/
  E : ℝ → ℂ
  /-- `Run.T` has type `ℝ`. -/
  T : ℝ
  /-- `Run.A` has type `ℝ`. -/
  A : ℝ
  /-- `Run.ok` has type `Small E T A`. -/
  ok : Small E T A
  /-- `Run.tiny` has type `T^2*A ≤ 1/4`. -/
  tiny : T^2*A ≤ 1/4

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

/-- `ξ` is given by `p.T^2*p.A`. -/
def ξ := p.T^2*p.A

theorem nonneg : 0 ≤ p.ξ := mul_nonneg (sq_nonneg _) p.ok.bound

theorem quarter : p.ξ ≤ 1/4 := p.tiny

theorem half : p.T^2*p.A ≤ 1/2 := p.tiny.trans (by norm_num)

theorem last_time : p.T ∈ Icc 0 p.T := right_mem_Icc.mpr p.ok.duration

/-- `track` is given by `(p.ok.from_rest z).choose`. -/
def track (z : ℂ) : ℝ → ℂ := (p.ok.from_rest z).choose
/-- `speed` is given by `(p.ok.from_rest z).choose_spec.choose`. -/
def speed (z : ℂ) : ℝ → ℂ := (p.ok.from_rest z).choose_spec.choose

theorem motion (z : ℂ) : Trajectory vacuum p.E p.T (p.track z) (p.speed z) ∧
    p.track z 0 = z ∧ p.speed z 0 = 0 := (p.ok.from_rest z).choose_spec.choose_spec

/-- `endpoint` is given by `p.track z p.T`. -/
def endpoint (z : ℂ) : ℂ := p.track z p.T

theorem agrees {z : ℂ} {x v : ℝ → ℂ} (h : Trajectory vacuum p.E p.T x v)
    (hx : x 0 = z) (hv : v 0 = 0) : EqOn x (p.track z) (Icc 0 p.T) :=
  (p.ok.unique h (p.motion z).1 (hx.trans (p.motion z).2.1.symm) hv (p.motion z).2.2).1

theorem approximation (z : ℂ) :
    ‖p.endpoint z - z - pull (shear p.E p.T) z‖ ≤ 2*p.ξ^2 * ‖z‖ :=
  p.ok.first_error p.half (p.motion z).1 (p.motion z).2.1 (p.motion z).2.2 p.last_time

theorem shear_bound : ‖shear p.E p.T‖ ≤ p.ξ/2 := by
  exact (shear_ceiling p.ok.duration p.ok.size).trans_eq (by unfold ξ; ring)

theorem close (z : ℂ) : ‖p.endpoint z-z‖ ≤ p.ξ*‖z‖ := by
  have ht := p.ok.displacement_error p.half
    (p.motion z).1 (p.motion z).2.1 (p.motion z).2.2 p.last_time
  have hr := (abs_le.mp ht).2
  change ‖p.endpoint z-z‖ - _ ≤ 2*p.ξ^2 * ‖z‖ at hr
  have hh : 2*p.ξ^2 + ‖shear p.E p.T‖ ≤ p.ξ := by
    nlinarith [p.shear_bound,p.quarter,p.nonneg]
  linarith only [hr,mul_le_mul_of_nonneg_right hh (norm_nonneg z)]

end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
