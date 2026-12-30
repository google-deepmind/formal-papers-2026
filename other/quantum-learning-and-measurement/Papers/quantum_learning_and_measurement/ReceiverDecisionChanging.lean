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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriven

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Field histories and time dependent controls between observations
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

open MeasureTheory
open scoped InnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A : Type*}

/-- An admissible moving configuration, possibly controlled by a quantum
register, with one common physical support and one reduced mass. -/
structure Motion (ν : Measure Ω) where
  /-- `Motion.geometry` has type `ℝ → Geometry ν`. -/
  geometry : ℝ → Geometry ν
  /-- `Motion.μ` has type `ℝ`. -/
  μ : ℝ
  /-- `Motion.b` has type `ℝ`. -/
  b : ℝ
  /-- `Motion.sameMass` has type `∀ t, (geometry t).μ = μ`. -/
  sameMass : ∀ t, (geometry t).μ = μ
  /-- `Motion.sameRadius` has type `∀ t, (geometry t).b = b`. -/
  sameRadius : ∀ t, (geometry t).b = b

variable (m : Motion ν) (E : A → ℝ → ℂ) (he : ∀ x, Continuous (E x))
  {T hbar : ℝ} (ht : 0 ≤ T) (hp : 0 < hbar)
  (C : ℝ → Lp H 2 ν →ₗ[ℂ] Lp H 2 ν) (hc : ∀ t ∈ Icc 0 T, (C t).IsSymmetric)
  (ψ : A → ℝ → Lp H 2 ν)
  (hψ : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (ψ x)
    (velocity ((m.geometry t).generator hbar (C t) (E x t)) (ψ x t)) t)

include he ht hp hc hψ

theorem Motion.separation (x y : A) (hy : ‖ψ y 0‖ = 1) :
    ‖ψ x T - ψ y T‖ ≤ ‖ψ x 0 - ψ y 0‖ +
      m.μ*m.b^2/(2*hbar) * (∫ t in (0:ℝ)..T, ‖E x t-E y t‖) := by
  let P : Segment A (Lp H 2 ν) := {
    time := T
    duration := ht
    energy := fun a t => (m.geometry t).generator hbar (C t) (E a t)
    symmetry := fun a t h => (m.geometry t).generator_symmetric hbar (hc t h) (E a t)
    state := ψ
    solution := hψ
    rate := fun a b t => m.μ*m.b^2/(2*hbar)*‖E a t-E b t‖
    smooth := fun a b => continuous_const.mul ((he a).sub (he b)).norm
    bound := fun a b t _ u hu => by
      simpa only [m.sameMass,m.sameRadius] using
        (m.geometry t).generator_rate hp (C t) (E a t) (E b t) u hu }
  have h := segment_bound P x y hy
  simpa only [P,cost,intervalIntegral.integral_const_mul] using h

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
