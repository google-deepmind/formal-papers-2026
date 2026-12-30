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

public import Papers.quantum_learning_and_measurement.ParityGateBlock

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two order inequalities for one labelled pair
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

lemma plus_formula :
    upper + contrast = (1/8:ℂ) •
      (pureChoi raysP + pureChoi ix + pureChoi ix + block (Real.sqrt 2+1) (Real.sqrt 2-1)) := by
  rw [upper,signed_dyads,block]
  push_cast
  module

lemma minus_formula :
    upper - contrast = (1/8:ℂ) •
      (pureChoi raysM + pureChoi zy + pureChoi zy + block (Real.sqrt 2-1) (Real.sqrt 2+1)) := by
  rw [upper,signed_dyads,block]
  push_cast
  module

lemma nnscale {t : ℝ} (ht : 0 ≤ t) : (0:ℂ) ≤ t := by exact_mod_cast ht

lemma eighth : (0:ℂ) ≤ 1/8 := by simp

theorem upper_plus : (upper + contrast).PosSemidef := by
  rw [plus_formula]
  exact ((((pure_pos _).add (pure_pos _)).add (pure_pos _)).add
    (block_pos factors.1 factors.2)).smul eighth

theorem upper_minus : (upper - contrast).PosSemidef := by
  rw [minus_formula]
  exact ((((pure_pos _).add (pure_pos _)).add (pure_pos _)).add
    (block_pos ((mul_comm _ _).trans factors.1) (by positivity))).smul eighth

theorem upper_pos : upper.PosSemidef := by
  have h : (1/2:ℂ) • ((upper + contrast) + (upper - contrast)) = upper := by module
  exact h ▸ (upper_plus.add upper_minus).smul (by simp : (0:ℂ) ≤ 1/2)

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
