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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputRawFeedback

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
variable {cap : ℕ → ℕ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}

/-- `prepare` is given by `fun i => launch L (T i.1) i.2`. -/
def prepare (L : Action n d b ι) (T : κ → Matrix d a ℂ) : Action n a b (κ × ι) :=
  fun i => launch L (T i.1) i.2

omit [DecidableEq b] in
omit [Fintype a] in
theorem prepare_stage [Finite a] {L : Action n d b ι} (hl : Stage L)
    {T : κ → Matrix d a ℂ} (ht : ∑ i, (T i)ᴴ * T i = 1) :
    Stage (prepare L T) := by
  let _ := Fintype.ofFinite a
  intro ζ _ Z c hz
  rw [← ht,Finset.smul_sum]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := sum_through (T i) (fun t : ζ × ι => L t.2 (Z t.1))
    (c := c) (by rw [Fintype.sum_prod_type]; exact hl _ _ hz)
  rwa [Fintype.sum_prod_type] at he

omit [DecidableEq a] [DecidableEq d] [DecidableEq b] [Fintype b] [DecidableEq n]
  [Fintype n] in
theorem prepare_map (L : Action n d b ι) (T : κ → Matrix d a ℂ) (V : Mat n) (X : Mat a) :
    channelMap (fun i => prepare L T i V) X =
      channelMap (fun i => L i V) (channelMap T X) := by
  simp only [channelMap,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    prepare,launch,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq b] [Fintype b] [DecidableEq n] [Fintype n] in
omit [DecidableEq a] in
theorem decode_paths (R : Paths n a b ω m) (Q : Fin m → Mat n) (X : Mat a) :
    decode (result R Q) X = channelMap (R Q) X := by
  classical
  rw [result,← picture_apply,decode_picture]
  rfl

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
