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

public import Papers.quantum_learning_and_measurement.PaperWitnessSpectral
public import Papers.quantum_learning_and_measurement.WordSpectralQuantum
public import Papers.quantum_learning_and_measurement.EchoPowers

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! S10. Make two calls to the same gate. The normalized Choi outputs distinguish
the identity from a bit flip. One isometry recovers both outputs. -/

open Matrix Phase Phase.UnitaryMemory
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

noncomputable section
namespace QuantumLearning.PaperWitness.Spectral
open WordSpectral CombFactor

/-- Each call contributes one factor of two to the trace. -/
def readPair (_ : Unit) : Mat (Slots 2 (Fin 2)) := (1/2 : ℂ) • 1

theorem read_pair (C : Mat (Slots 2 (Fin 2))) :
    operators readPair C = (1/4:ℂ) • C := by
  simp only [operators,readPair,Fintype.sum_unique,conjTranspose_smul,conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul]
  norm_num

theorem normalized_pair : QuantumNormalized (n := Fin 2) (m := 2) readPair := by
  intro X hx
  rw [read_pair,Matrix.trace_smul,copies_trace,trace_two (unitary_channel X hx),smul_eq_mul]
  norm_num

theorem repeated_pair :
    ∃ (B : Strategy 2 (Fin 2))
      (R : Matrix ((Slots 2 (Fin 2) × Unit) × Bool × Result B) (Result B) ℂ),
      Rᴴ * R = 1 ∧
      processing (B := B) R (U true) = (1/4:ℂ) • copies 2 (choiOp (U true)) ∧
      processing (B := B) R (V true) = (1/4:ℂ) • copies 2 (choiOp (V true)) ∧
      processing (B := B) R (U true) ≠ processing (B := B) R (V true) := by
  obtain ⟨B,h⟩ := universal_repeated 2 (first true) (second true)
  obtain ⟨R,hr,hu,hv⟩ := h.quantum normalized_pair
  rw [read_pair] at hu hv
  refine ⟨B,R,hr,hu,hv,?_⟩
  rw [hu,hv]
  intro e
  let z : Slots 2 (Fin 2) := fun _ => (0,0)
  have f := congrArg (fun A => A z z) e
  norm_num [Matrix.smul_apply,copies_apply,choiOp,vecMulVec_apply,Pi.star_apply,choiKet,
    z,U,V,n,Fin.prod_univ_two] at f

end QuantumLearning.PaperWitness.Spectral
end

end Papers.quantum_learning_and_measurement
