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

public import Papers.quantum_learning_and_measurement.ReceiverSkyDifference
public import Papers.quantum_learning_and_measurement.ReceiverSkyTransfer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact error in resolving two retarded solar phases
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- Abbreviation for `Uniform.experiment last p`. -/
abbrev runAt (last p : ℝ) := Uniform.experiment last p
/-- Abbreviation for `middle (last-finish) p`. -/
abbrev middleAt (last p : ℝ) := middle (last-finish) p

lemma same_span (last p q : ℝ) :
    (runAt last p).T = (runAt last q).T := rfl

lemma same_size (last p q : ℝ) :
    (runAt last p).A = (runAt last q).A := by
  simp only [runAt,Uniform.experiment,Uniform.window,solar,Orbit.limit,Orbit.strength]

theorem detailed_difference (last p q : ℝ) (z : ℂ) :
    let P := runAt last p
    let Q := runAt last q
    let W := runAt last (gapPhase p q)
    ‖P.endpoint z-Q.endpoint z-‖gap p q‖ • pull (shear W.E W.T) z‖ ≤
        6*W.ξ^2*‖gap p q‖*‖z‖ := by
  intro P Q W
  have hd : ∀ t, P.E t-Q.E t = ‖gap p q‖ • W.E t := gap_wave (last-finish) p q
  have rel := transfer_bound P Q W ‖gap p q‖ (norm_nonneg (gap p q))
    (same_span last p (gapPhase p q)) (same_span last q (gapPhase p q))
    (same_size last p (gapPhase p q)) (same_size last q (gapPhase p q)) hd z
  exact rel

theorem strong_axis (last p : ℝ) :
    let W := runAt last p
    12*W.ξ^2 < W.magnitude := by
  intro W
  have h := Uniform.ceiling_size (solar (last-finish) p) (in_band (last-finish) p)
  have g := Uniform.floor_shear (solar (last-finish) p) (in_band (last-finish) p)
  exact strong_bound W h g

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
