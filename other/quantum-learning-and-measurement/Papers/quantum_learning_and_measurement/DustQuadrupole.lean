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

public import Papers.quantum_learning_and_measurement.DustIsolated
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The radiative tide of a projected harmonic orbit
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

/-- The four derivatives are ordinary derivatives, including at the observation time.
The last one is twice the complex tidal field. -/
structure Radiates (Q E : ℝ → ℂ) : Prop where
  /-- `Radiates.differentiates` in the radiative tide of a projected harmonic orbit. -/
  differentiates : ∃ A B C : ℝ → ℂ, ∀ t : ℝ,
    HasDerivAt Q (A t) t ∧ HasDerivAt A (B t) t ∧ HasDerivAt B (C t) t ∧
    HasDerivAt C (2 * E t) t

/-- `binary` is given by `4*k*(ω:ℂ)^2 *((ω:ℂ)^2*(z t)^2 - (p t)^2)`. -/
def binary (z p : ℝ → ℂ) (ω k : ℝ) (t : ℝ) : ℂ :=
  4*k*(ω:ℂ)^2 *((ω:ℂ)^2*(z t)^2 - (p t)^2)

theorem quadrupole {z p : ℝ → ℂ} {ω : ℝ} (k : ℝ)
    (hz : ∀ t, HasDerivAt z (p t) t)
    (hp : ∀ t, HasDerivAt p (-((ω : ℂ) ^ 2) * z t) t) :
    Radiates (fun t => (k:ℂ) * (z t * z t)) (binary z p ω k) := by
  refine ⟨⟨fun t => (2*k:ℂ)*(z t*p t),
    fun t => (2*k:ℂ)*(p t*p t - (ω:ℂ)^2*(z t*z t)),
    fun t => (-8*k*(ω:ℂ)^2)*(z t*p t),fun t => ?_⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · convert ((hz t).mul (hz t)).const_mul (k:ℂ) using 1
    ring
  · convert ((hz t).mul (hp t)).const_mul (2*k:ℂ) using 1
    ring
  · convert (((hp t).mul (hp t)).fun_sub
      (((hz t).mul (hz t)).const_mul ((ω:ℂ)^2))).const_mul (2*k:ℂ) using 1
    ring
  · convert ((hz t).mul (hp t)).const_mul (-8*k*(ω:ℂ)^2) using 1
    unfold binary
    ring

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
