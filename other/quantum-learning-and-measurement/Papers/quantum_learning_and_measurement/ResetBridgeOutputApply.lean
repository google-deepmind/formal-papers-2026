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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputSequential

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

omit [Fintype b] [DecidableEq b] in
theorem picture_apply (M : ω → Matrix b a ℂ) :
    picture (Radius.Slot.applyK M) = output M := by
  ext i j
  rw [picture,Matrix.of_apply,Radius.Slot.applyK_eval,Matrix.sum_apply,output,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [outer_apply]
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

omit [DecidableEq a] [DecidableEq b] [Fintype b] [DecidableEq e] in
theorem split_map (L : Matrix (b × e) a ℂ) (X : Mat a) :
    channelMap (Radius.split L) X = omitEnv (L * X * Lᴴ) := by
  ext i j
  rw [channelMap,Matrix.sum_apply,omitEnv_apply]
  rfl

omit [DecidableEq a] [DecidableEq b] [Fintype b] [DecidableEq e] in
theorem discard (L : ω → Matrix (b × e) a ℂ) (X : Mat a) :
    channelMap (fun i : ω × e => Radius.split (L i.1) i.2) X = omitEnv (channelMap L X) := by
  rw [channelMap,Fintype.sum_prod_type,channelMap,map_sum]
  exact Finset.sum_congr rfl fun i _ => split_map (L i) X

omit [DecidableEq b] [DecidableEq e] [Fintype a] in
theorem discard_complete {L : ω → Matrix (b × e) a ℂ}
    (hL : ∑ i, (L i)ᴴ * L i = 1) :
    ∑ i : ω × e, (Radius.split (L i.1) i.2)ᴴ * Radius.split (L i.1) i.2 = 1 := by
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun i _ => Radius.split_gram (L i)).trans hL

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
