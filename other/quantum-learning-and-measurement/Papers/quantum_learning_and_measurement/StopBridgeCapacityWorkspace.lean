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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityDilation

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
/-- `fold` in the companion construction. -/
def fold (p : ℕ) (R : Type) [Fintype R] :
    Ket (Direction p × R) ≃ₗᵢ[ℂ] Probe p (Ket R) where
  toFun x := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => x (i,j)))
  invFun x := WithLp.toLp 2 (fun u => x u.1 u.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,EuclideanSpace.norm_sq_eq x,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => EuclideanSpace.norm_sq_eq _

/-- `spectator` in the companion construction. -/
def spectator (D R : Type) [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] :
    Mat D →ₐ[ℂ] Mat (D × R) where
  toFun := channelTail
  map_zero' := by simp [channelTail]
  map_one' := one_kronecker_one
  map_add' _ _ := add_kronecker _ _ _
  map_mul' x y := by
    simp only [channelTail,← mul_kronecker_mul,Matrix.one_mul]
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one,channelTail,smul_kronecker,one_kronecker_one]

/-- `amplify` is given by `(fold p R).conjStarAlgEquiv.toAlgEquiv.toAlgHom.comp
(Matrix.toEuclideanCLM.toAlgEquiv.toAlgHom.comp (spectator _ _))`. -/
def amplify (p : ℕ) (R : Type) [Fintype R] [DecidableEq R] :
    Mat (Direction p) →ₐ[ℂ] (Probe p (Ket R) →L[ℂ] Probe p (Ket R)) :=
  (fold p R).conjStarAlgEquiv.toAlgEquiv.toAlgHom.comp
    (Matrix.toEuclideanCLM.toAlgEquiv.toAlgHom.comp (spectator _ _))

theorem amplify_eval (X : Mat (Direction p)) (v : Probe p (Ket R)) :
    amplify p R X v = fold p R
      (WithLp.toLp 2 (channelTail X *ᵥ ((fold p R).symm v).ofLp)) := by
  rfl

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
