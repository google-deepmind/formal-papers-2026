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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTransfer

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

omit [DecidableEq b] in
theorem transfer_experiment (hr : Runs n b budget R) : Radius.Slot.Experiment (transfer R) := by
  refine ⟨Radius.Slot.applyK_complete _,?_⟩
  intro C hc
  choose Z hz he using fun j => unitAmp_choi_decomposition (hc j)
  have ht : tensor C = ∑ s : Slots m n, tensor (fun j => choiOp (Z j (s j))) := by
    rw [funext he,tensor_kraus]
  let Q := fun x : Slots m n × ω => R (fun j => Z j (x.1 j)) x.2
  refine ⟨_,inferInstance,Q,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    exact product_balance hr Z hz
  rw [ht,map_sum,Radius.operator,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => (transfer_pure hr (fun j => Z j (s j))).symm

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem picture_paths (B : ω → Matrix b a ℂ) : Radius.operator B = output B := by
  ext i j
  rw [Radius.operator_apply,output,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => (outer_apply _ _ _ _).symm

/-- `repeatOutput` is given by `output (R (fun _ => V))`. -/
def repeatOutput (R : Paths n a b ω m) (V : Mat n) := output (R (fun _ => V))

omit [DecidableEq b] in
theorem repeat_eq (hr : Runs n b budget R) : Radius.Slot.original (transfer R) = repeatOutput R :=
    by
  funext V
  exact (transfer_pure hr (fun _ => V)).trans (picture_paths _)

/-- `Sequential` is given by `∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m), Runs n b budget
R ∧ Local f T D (repeatOutput R)`. -/
def Sequential (budget m : ℕ) (f : (Fin p → ℝ) → Mat n)
    (T : Operation a b) (D : Fin p → Operation a b) :=
  ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m),
    Runs n b budget R ∧ Local f T D (repeatOutput R)

omit [DecidableEq b] in
theorem Sequential.joint {T : Operation a b} (hs : Sequential budget m f T D) :
    Joint m f T D := by
  obtain ⟨_,_,R,hr,hl⟩ := hs
  exact ⟨_,transfer_experiment hr,by rw [repeat_eq hr]; exact hl⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
