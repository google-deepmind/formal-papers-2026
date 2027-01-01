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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputFormSlice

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

theorem mix_sum (X : Mat a) :
    (∑ i : b, ∑ j : a, Matrix.single i j (1:ℂ) * X * Matrix.single j i (1:ℂ)) =
      X.trace • (1 : Mat b) := by
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.sum_apply,Matrix.single_apply,Matrix.trace,
      h,ite_and,eq_comm]

/-- `returner` is given by `Q * Matrix.single i.1 i.2 (1:ℂ) * P`. -/
def returner (Q : Mat b) (P : Mat a) (i : b × a) :=
  Q * Matrix.single i.1 i.2 (1:ℂ) * P

theorem mixed_map (Q : Mat b) (P X : Mat a) :
    channelMap (returner Q P) X = (Pᴴ * P * X).trace • (Q * Qᴴ) := by
  rw [channelMap,Fintype.sum_prod_type,Matrix.trace_mul_cycle Pᴴ P X,
    Matrix.trace_mul_cycle X Pᴴ P]
  have h := congrArg (fun Z : Mat b => Q * Z * Qᴴ) (mix_sum (b := b) (P * X * Pᴴ))
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_assoc] at h
  simpa only [returner,Matrix.conjTranspose_mul,Matrix.conjTranspose_single,star_one,
    Matrix.mul_assoc] using h

theorem mixed_gram (Q : Mat b) (P : Mat a) :
    ∑ i, (returner Q P i)ᴴ * returner Q P i = (Q * Qᴴ).trace • (Pᴴ * P) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm,Matrix.trace_mul_comm]
  have h := congrArg (fun Z : Mat a => Pᴴ * Z * P) (mix_sum (b := a) (Qᴴ * Q))
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_assoc] at h
  simpa only [returner,Matrix.conjTranspose_mul,Matrix.conjTranspose_single,star_one,
    Matrix.mul_assoc] using h

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
