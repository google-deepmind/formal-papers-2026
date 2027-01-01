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

public import Papers.quantum_learning_and_measurement.LearnBridgeDensityCoordinates
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positivity and normalization of the reduced density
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

omit [FiniteDimensional ℂ H] in
theorem adjoint (A : Op H) : value v (star A) = star (value v A) := by
  change inner ℂ v (send A.adjoint v) = star (inner ℂ v (send A v))
  rw [← send_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

theorem hermitian : (density v).IsHermitian := by
  ext i j
  change star (value v (chart H (Matrix.single i j 1))) = value v (chart H (Matrix.single j i 1))
  rw [← adjoint,← map_star]
  change value v (chart H (Matrix.single i j (1:ℂ)).conjTranspose) = _
  rw [Matrix.conjTranspose_single,star_one]

omit [FiniteDimensional ℂ H] in
theorem nonnegative {A : Op H} (ha : 0 ≤ A) : 0 ≤ value v A := by
  let B := CFC.sqrt A
  have h : effect B = A := by
    change star B * B = A
    rw [(CFC.sqrt_nonneg A).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ ha]
  rw [← h]
  change 0 ≤ inner ℂ v (send (effect B) v)
  rw [Readout.send_effect,ContinuousLinearMap.adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K]
  rw [Complex.nonneg_iff]
  simp [← Complex.ofReal_pow]

theorem positive : (density v).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hermitian v,fun x => ?_⟩
  rw [dotProduct_comm,← Matrix.trace_vecMulVec,← Matrix.mul_vecMulVec,Matrix.trace_mul_comm,
      coordinate]
  exact nonnegative v (map_nonneg (chart H) (Matrix.posSemidef_vecMulVec_self_star x).nonneg)

theorem normalized (hv : ‖v‖ = 1) : 0 ≤ density v ∧ (density v).trace = 1 :=
  ⟨(positive v).nonneg,by rw [trace,hv,one_pow,Complex.ofReal_one]⟩


end Density
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
