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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityWorkspace

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {C : ι → Operation (Entry D A) B}
theorem amplify_coord (X : Mat (Direction p)) (v : Probe p (Ket R)) (i : Direction p)
    (j : R) : amplify p R X v i j = ∑ t, X i t * v t j := by
  change ∑ u : Direction p × R, channelTail X (i,j) u * v u.1 u.2 = _
  simp [Fintype.sum_prod_type,channelTail,Matrix.kroneckerMap_apply,Matrix.one_apply,
    mul_ite,ite_mul]

theorem amplify_mode (i : Fin p) : amplify p R (Star.mode i) = starGenerator (Ket R) i := by
  ext x a j
  rw [amplify_coord,Star.mode,starGenerator_apply]
  cases a with
  | none => simp [Matrix.single_apply, kick, ite_mul]
  | some a =>
    by_cases h : i = a <;> simp [Matrix.single_apply, kick, ite_mul, h, eq_comm]

theorem amplify_pulse (θ : Params p) :
    amplify p R (Star.U p θ) = pulse (Ket R) θ := by
  let +nondep : NormedAlgebra ℚ (Mat (Direction p)) :=
    .restrictScalars ℚ ℂ (Mat (Direction p))
  have hc : Continuous (amplify p R) :=
    (amplify p R).toLinearMap.continuous_of_finiteDimensional
  rw [Star.U,exponential,NormedSpace.map_exp _ hc,map_sum,pulse,operatorExp]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← IsScalarTower.algebraMap_smul ℂ,map_smul,amplify_mode,IsScalarTower.algebraMap_smul]

theorem pulse_fold (θ : Params p) (x : Ket (Direction p × R)) :
    pulse (Ket R) θ (fold p R x) =
      fold p R (WithLp.toLp 2 (channelTail (Star.U p θ) *ᵥ x.ofLp)) := by
  rw [← amplify_pulse,amplify_eval,LinearIsometryEquiv.symm_apply_apply]

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
