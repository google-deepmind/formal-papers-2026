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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionEvolution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A coherent interrogation, allowing arbitrary common controls
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal

theorem constant_norm {f : ℝ → H} {K : ℝ → H →ₗ[ℂ] H} {T : ℝ}
    (hK : ∀ t ∈ Icc 0 T, (K t).IsSymmetric)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (velocity (K t) (f t)) t)
    {u : ℝ} (hu : u ∈ Icc 0 T) : ‖f u‖ = ‖f 0‖ := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 u) :
      HasDerivAt (fun x => ‖f x‖^2) ((fun _ : ℝ => (0:ℝ)) t) t := by
    rw [uIcc_of_le hu.1] at ht
    have hm : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hu.2⟩
    simpa only [radial_zero (hK t hm),mul_zero] using (hf t hm).norm_sq
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp h.symm)

variable {E : Type*}

/-- Segment in A coherent interrogation, allowing arbitrary common controls. -/
structure Segment (E H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- `Segment.time` has type `ℝ`. -/
  time : ℝ
  /-- `Segment.duration` has type `0 ≤ time`. -/
  duration : 0 ≤ time
  /-- `Segment.energy` has type `E → ℝ → H →ₗ[ℂ] H`. -/
  energy : E → ℝ → H →ₗ[ℂ] H
  /-- `Segment.symmetry` has type `∀ x, ∀ t ∈ Icc 0 time, (energy x t).IsSymmetric`. -/
  symmetry : ∀ x, ∀ t ∈ Icc 0 time, (energy x t).IsSymmetric
  /-- `Segment.state` has type `E → ℝ → H`. -/
  state : E → ℝ → H
  /-- `Segment.solution` has type `∀ x, ∀ t ∈ Icc 0 time, HasDerivAt (state x)`. -/
  solution : ∀ x, ∀ t ∈ Icc 0 time, HasDerivAt (state x)
    (velocity (energy x t) (state x t)) t
  /-- `Segment.rate` has type `E → E → ℝ → ℝ`. -/
  rate : E → E → ℝ → ℝ
  /-- `Segment.smooth` has type `∀ x y, Continuous (rate x y)`. -/
  smooth : ∀ x y, Continuous (rate x y)
  /-- `Segment.bound` in A coherent interrogation, allowing arbitrary common controls. -/
  bound : ∀ x y, ∀ t ∈ Icc 0 time, ∀ v : H, ‖v‖ = 1 →
    ‖energy x t v - energy y t v‖ ≤ rate x y t

/-- `cost` is given by `∫ t in (0:ℝ)..P.time, P.rate x y t`. -/
def cost (P : Segment E H) (x y : E) : ℝ := ∫ t in (0:ℝ)..P.time, P.rate x y t

theorem segment_bound (P : Segment E H) (x y : E) (hu : ‖P.state y 0‖ = 1) :
    ‖P.state x P.time - P.state y P.time‖ ≤
      ‖P.state x 0-P.state y 0‖ + cost P x y :=
  hamiltonian_distance P.duration (P.smooth x y) (P.symmetry x)
    (P.solution x) (P.solution y) (fun t ht =>
      P.bound x y t ht _ ((constant_norm (P.symmetry y) (P.solution y) ht).trans hu))

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
