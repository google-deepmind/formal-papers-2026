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

public import Papers.quantum_learning_and_measurement.LearnBridgeEffectMeasure
public import Papers.quantum_learning_and_measurement.BlockTraceNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matrix coordinates of a normal state on the accessible register
-/

open MeasureTheory Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Density
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower
open Probe (Op expect)
open Readout (sendL send_one send_adjoint effect reduced)
open Setting (send)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    (v : Joint E H) (w : Joint F H)

variable (H) in
/-- Abbreviation for `Fin (Module.finrank ℂ H)`. -/
abbrev Ix := Fin (Module.finrank ℂ H)

variable (H) in
/-- `chart` in matrix coordinates of a normal state on the accessible register. -/
def chart : Mat (Ix H) ≃⋆ₐ[ℂ] Op H :=
  (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ H)).symm.trans
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      map_star' := LinearMap.adjoint_toContinuousLinearMap }

/-- `value` is given by `(expect v).comp sendL`. -/
def value : Op H →L[ℂ] ℂ := (expect v).comp sendL

/-- `density` is given by `Matrix.of fun i j => value v (chart H (Matrix.single j i 1))`. -/
def density : Mat (Ix H) := Matrix.of fun i j => value v (chart H (Matrix.single j i 1))

theorem coordinate (A : Mat (Ix H)) :
    (A * density v).trace = value v (chart H A) := by
  have h (i j : Ix H) : Matrix.single i j (A i j) = A i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  conv_rhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,map_sum,h,map_smul,smul_eq_mul,
    density,Matrix.of_apply]

theorem trace : (density v).trace = (↑(‖v‖^2):ℂ) := by
  have h := coordinate v 1
  rw [one_mul,map_one] at h
  rw [h]
  change inner ℂ v (send (1:Op H) v) = _
  rw [send_one]
  exact Probe.expect_one v

theorem pair_reduced (A : Mat (Ix H)) :
    Block.Lower.pair A (density v) = reduced v (chart H A) := by
  rw [Block.Lower.pair,coordinate]
  rfl


end Density
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
