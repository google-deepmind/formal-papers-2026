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

public import Papers.quantum_learning_and_measurement.WordFamilyBase
public import Papers.quantum_learning_and_measurement.WordSpectralFamilyRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pulling a measurement back through an arbitrary output operation
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperAudit.Output
open QuantumLearning.WordSpectral

variable {a b k y : Type} [Fintype a] [Fintype b] [Fintype k]

/-- `effect` is given by `∑ j, (K j)ᴴ * M * K j`. -/
def effect (K : k → Matrix b a ℂ) (M : Mat b) : Mat a :=
  ∑ j, (K j)ᴴ * M * K j

omit [Fintype a] in
theorem positive (K : k → Matrix b a ℂ) {M : Mat b} (h : M.PosSemidef) :
    (effect K M).PosSemidef :=
  posSemidef_sum _ fun j _ => h.conjTranspose_mul_mul_same (K j)

theorem move (K : k → Matrix b a ℂ) (M : Mat b) (X : Mat a) :
    (effect K M * X).trace = (M * operators K X).trace := by
  simp only [effect, operators, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ((K j)ᴴ * (M * (K j * X))).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

variable [Fintype y] [DecidableEq b]

theorem total (K : k → Matrix b a ℂ) {M : y → Mat b} (hm : ∑ t, M t = 1)
    (X : Mat a) : ∑ t, (effect K (M t) * X).trace = (operators K X).trace := by
  simp_rw [move]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hm, Matrix.one_mul]

end QuantumLearning.PaperAudit.Output

end

end Papers.quantum_learning_and_measurement
