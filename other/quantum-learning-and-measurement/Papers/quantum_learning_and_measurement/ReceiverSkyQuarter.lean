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

public import Papers.quantum_learning_and_measurement.ReceiverSkyRotation
public import Papers.quantum_learning_and_measurement.ReceiverSkyCrossing

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reversing the tide by advancing the orbit a quarter turn
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Tidal.Flow

/-- `arrivals` is given by `Grain.fraction r ((Uniform.experiment last p).meets r)`. -/
def arrivals (last p r : ℝ) := Grain.fraction r ((Uniform.experiment last p).meets r)

lemma orbit_reversal (e p t : ℝ) :
    (solar e (p+π/2)).incident t = -(solar e p).incident t := by
  rw [Orbit.retarded,Orbit.retarded]
  have h : 2*(solar e (p+π/2)).angle t = 2*(solar e p).angle t + π := by
    simp only [solar,Orbit.angle]
    ring
  change (amplitude:ℂ) * Orbit.harmonic aspect ((solar e (p+π/2)).angle t) =
    -((amplitude:ℂ) * Orbit.harmonic aspect ((solar e p).angle t))
  rw [← mul_neg]
  apply congrArg ((amplitude:ℂ) * ·)
  apply Complex.ext <;> simp only [Orbit.harmonic,h,Real.cos_add_pi,
    Real.sin_add_pi,Complex.neg_re,Complex.neg_im,mul_neg]

theorem opposite_counts (last p : ℝ) {r : ℝ} (hr : 0 < r) :
    arrivals last (p+π/2) r = arrivals last p r := by
  have H : ∀ t, (Uniform.experiment last (p+π/2)).E t = -(Uniform.experiment last p).E t :=
    orbit_reversal (last-finish) p
  exact turn_counts (p:=Uniform.experiment last p) (q:=Uniform.experiment last (p+π/2))
    rfl H hr

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
