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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputBalance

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
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}

/-- `coefficients` is given by `Matrix.of fun i s => R (tuple s) x i.1 i.2`. -/
def coefficients (R : Paths n a b ω m) (x : ω) : Matrix (b × a) (Slots m n) ℂ :=
  Matrix.of fun i s => R (tuple s) x i.1 i.2

/-- `transfer` is given by `Radius.Slot.applyK (coefficients R)`. -/
def transfer (R : Paths n a b ω m) := Radius.Slot.applyK (coefficients R)

omit [Fintype n] [DecidableEq n] in
theorem product_tensor (Q : Fin m → Mat n) :
    tensor (fun j => choiOp (Q j)) = vecMulVec (product Q) (star (product Q)) := by
  ext s t
  simp [tensor,choiOp,vecMulVec,product,Finset.prod_mul_distrib]

omit [DecidableEq b] in
theorem coefficients_apply (hr : Runs n b budget R) (Q : Fin m → Mat n) (x : ω) :
    coefficients R x *ᵥ product Q = fun i => R Q x i.1 i.2 := by
  funext i
  have he := Matrix.ext_iff.mpr (expansion hr Q x) i.1 i.2
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he
  rw [← he,Matrix.mulVec_apply,dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq b] in
theorem transfer_pure (hr : Runs n b budget R) (Q : Fin m → Mat n) :
    transfer R (tensor (fun j => choiOp (Q j))) = Radius.operator (R Q) := by
  rw [transfer,Radius.Slot.applyK_eval,product_tensor,Radius.operator]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,coefficients_apply hr]
  rfl

omit [Fintype n] [DecidableEq n] in
theorem tensor_kraus (Z : Fin m → ι → Mat n) :
    tensor (fun j => ∑ i, choiOp (Z j i)) =
      ∑ s : Fin m → ι, tensor (fun j => choiOp (Z j (s j))) := by
  ext a b
  simp only [Matrix.sum_apply,tensor,Matrix.of_apply]
  exact Fintype.prod_sum (κ := fun _ : Fin m => ι)
    (fun j i => choiOp (Z j i) (a j) (b j))

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
