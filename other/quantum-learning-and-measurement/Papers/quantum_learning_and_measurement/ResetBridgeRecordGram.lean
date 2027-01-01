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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open scoped ENNReal
open QuantumLearning.Control
variable {s : Set Y} {ν : Measure Y}
open QuantumLearning.CombFactor
variable {K : Mat (β × α)} {O : Operation α β}

/-- `rows` is given by `Matrix.of (fun r x => C.op r x.1 x.2)`. -/
def rows (C : Operation α β) : Matrix C.aux (β × α) ℂ :=
  Matrix.of (fun r x => C.op r x.1 x.2)

/-- `dualChoi` is given by `(rows C)ᴴ * rows C`. -/
def dualChoi (C : Operation α β) : Mat (β × α) := (rows C)ᴴ * rows C

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma dualChoi_pos (C : Operation α β) : (dualChoi C).PosSemidef :=
  posSemidef_conjTranspose_mul_self _

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma dualChoi_apply (C : Operation α β) (i j : β) (x y : α) :
    dualChoi C (i,x) (j,y) = ∑ r, conj (C.op r i x) * C.op r j y := by
  rw [dualChoi, Matrix.mul_apply]
  rfl

/-- `factor` in the companion construction. -/
def factor (K : Mat (β × α)) : Operation α β where
  aux := β × α
  finite := inferInstance
  op r := Matrix.of (fun i x => CFC.sqrt K r (i,x))

lemma rows_factor (K : Mat (β × α)) : rows (factor K) = CFC.sqrt K := rfl

theorem factor_reconstruct (hk : K.PosSemidef) : dualChoi (factor K) = K := by
  change (CFC.sqrt K)ᴴ * CFC.sqrt K = K
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ hk.nonneg

omit [Fintype α] [DecidableEq α] in
lemma dualChoi_fold (C : Operation α β) : traceOut (dualChoi C) = C.pull 1 := by
  ext x y
  simp only [traceOut,dualChoi_apply, Operation.pull, Matrix.mul_one, Matrix.sum_apply,
    Matrix.mul_apply,conjTranspose_apply,Complex.star_def]
  exact Finset.sum_comm

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
