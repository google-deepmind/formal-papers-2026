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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotEquivalence
public import Papers.quantum_learning_and_measurement.StopBridgeEachCut
public import Papers.quantum_learning_and_measurement.StopBridgeQuantumOutput
public import Papers.quantum_learning_and_measurement.StopBridgeStinespring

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

/-- `picture` is given by `Matrix.of fun i j => F (Matrix.single i.2 j.2 1) i.1 j.1`. -/
def picture (F : Operation a b) : Mat (b × a) :=
  Matrix.of fun i j => F (Matrix.single i.2 j.2 1) i.1 j.1

/-- `decode` in the companion construction. -/
def decode (C : Mat (b × a)) : Operation a b where
  toFun X := ∑ i, ∑ j, X i j • C.submatrix (fun z => (z,i)) (fun z => (z,j))
  map_add' X Y := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c X := by simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,
    Finset.smul_sum,RingHom.id_apply]

omit [Fintype b] [DecidableEq b] in
omit [Fintype a] in
theorem picture_injective [Finite a] : Function.Injective (picture (a := a) (b := b)) := by
  let _ := Fintype.ofFinite a
  intro F G h
  apply choi_injective
  ext i j
  exact Matrix.ext_iff.mpr h (i.2,i.1) (j.2,j.1)

omit [Fintype b] [DecidableEq b] in
theorem picture_decode (C : Mat (b × a)) : picture (decode C) = C := by
  have he (i j : a) :
      decode C (Matrix.single i j 1) = C.submatrix (fun z => (z,i)) (fun z => (z,j)) := by
    simp [decode,Matrix.single_apply,ite_and]
  ext i j
  rw [picture,Matrix.of_apply,he]
  rfl

omit [Fintype b] [DecidableEq b] in
theorem decode_picture (F : Operation a b) : decode (picture F) = F :=
  picture_injective (picture_decode _)

omit [Fintype b] [DecidableEq b] [DecidableEq e] in
theorem picture_cross (N : Matrix (b × e) a ℂ) :
    picture (Operations.cross N N) = Radius.reduced N := by
  ext i j
  rw [picture,Matrix.of_apply,Operations.cross_unit,Radius.reduced,Radius.operator_apply]
  rfl

omit [Fintype b] [DecidableEq b] [DecidableEq n] [DecidableEq h] in
theorem picture_returned (K : Matrix (b × h) (Slots m n × a) ℂ) (V : Mat n) :
    picture (returned K V) = Radius.output K V :=
  picture_cross _

omit [Fintype b] [DecidableEq b] [DecidableEq n] [DecidableEq h] in
omit [DecidableEq a] in
theorem decode_output (K : Matrix (b × h) (Slots m n × a) ℂ) (V : Mat n) :
    decode (Radius.output K V) = returned K V := by
  classical
  rw [← picture_returned,decode_picture]

omit [Fintype b] [DecidableEq b] in
omit [Fintype a] in
theorem check_units [Finite a] (F G : Operation a b) :
    F = G ↔ ∀ i j, F (Matrix.single i j 1) = G (Matrix.single i j 1) := by
  let _ := Fintype.ofFinite a
  refine ⟨fun h _ _ => h ▸ rfl,fun h => ?_⟩
  apply picture_injective
  ext i j
  exact Matrix.ext_iff.mpr (h i.2 j.2) i.1 j.1

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
