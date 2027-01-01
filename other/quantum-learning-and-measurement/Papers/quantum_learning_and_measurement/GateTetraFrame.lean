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

public import Papers.quantum_learning_and_measurement.GateTetraCenter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An orthonormal frame with the optimal decision amplitudes
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `frame` is given by `col (1/2) (a/c)`. -/
def frame := col (1/2) (a/c)
/-- `post` is given by `chain wire * S`. -/
def post := chain wire * S

lemma positive_c : 0 < c := by linarith [c_bounds.1]

lemma angle_ratio : (a/c)^2*(1-a^2) = 3/4 := by
  have hh := c_sq
  unfold b at hh
  have hn := positive_c
  field_simp
  linarith

lemma orthogonal : frameᴴ * frame = 1 := by
  ext g k
  rw [frame,column_inner,Matrix.one_apply]
  have he := angle_ratio
  split
  · rw [show (1/2:ℝ)*(1/2)+(a/c)*(a/c)*(3*(1-a^2))/3 = 1 by linarith,Complex.ofReal_one]
  rw [show (1/2:ℝ)*(1/2)+(a/c)*(a/c)*(-1*(1-a^2))/3 = 0 by linarith,Complex.ofReal_zero]

theorem overlap (g k : Label) :
    (frameᴴ * post) g k = if g = k then ((right/2:ℝ):ℂ) else ((wrong/2:ℝ):ℂ) := by
  rw [frame,post,output,column_inner]
  have he : (a/c)*(2*a)*(1-a^2) = 3*c/2 := by
    have hh := c_sq
    unfold b at hh
    have hn := positive_c
    field_simp
    linarith
  split <;> congr 1
  · unfold right; linarith
  unfold wrong; linarith


end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
