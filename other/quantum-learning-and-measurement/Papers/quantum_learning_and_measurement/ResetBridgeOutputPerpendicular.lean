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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputMixedUniform

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
variable {W : Matrix b (Slots m n × a) ℂ}
  {L : Matrix (n × r) a ℂ} {J : Matrix (b × Fin m) (n × r) ℂ}
variable {T S A : Ket b} {x : Ket a}

/-- `perpendicular` is given by `1 - outerKet T`. -/
def perpendicular (T : Ket b) : Mat b := 1 - outerKet T

theorem perpendicular_apply (T S : Ket b) :
    act (perpendicular T) S = S - ⟪T,S⟫_ℂ • T := by
  rw [perpendicular,channel_act_sub]
  ext i
  change ((1:Mat b) *ᵥ S.ofLp) i - (outerKet T *ᵥ S.ofLp) i =
    S i - ⟪T,S⟫_ℂ * T i
  rw [Matrix.one_mulVec,EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  simp only [outerKet,Matrix.mulVec,Matrix.vecMulVec_apply,dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem perpendicular_norm (ht : ‖T‖ = 1) (S : Ket b) :
    ‖act (perpendicular T) S‖^2 = ‖S‖^2 - ‖⟪T,S⟫_ℂ‖^2 := by
  rw [perpendicular_apply,norm_sub_sq (𝕜 := ℂ),norm_smul,ht,mul_one,inner_smul_right,
    ← inner_conj_symm T S,RCLike.re_to_complex,Complex.sq_norm]
  simp only [Complex.mul_re,Complex.normSq_apply,Complex.conj_re,Complex.conj_im]
  ring

theorem perpendicular_reset (ht : ‖T‖ = 1) (ha : ‖A‖ = 1) (S : Ket b) :
    1 - rp (outerKet T) (resetState S A) =
      ‖act (perpendicular T) S‖^2 + (1 - ‖S‖^2) * ‖act (perpendicular T) A‖^2 := by
  rw [reset_pair,resetFidelity,perpendicular_norm ht,perpendicular_norm ht,ha]
  ring

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
