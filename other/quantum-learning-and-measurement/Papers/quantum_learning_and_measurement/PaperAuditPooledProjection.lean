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

public import Papers.quantum_learning_and_measurement.GateTetraSeparation
public import Papers.quantum_learning_and_measurement.GateTetraList

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An order comparison for two projections
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {Z : Type} [Fintype Z] {P Q : Mat Z} {α u s t : ℝ}

/-- Fields of `Projector` for an order comparison for two projections: `herm`, `idem`. -/
structure Projector (P : Mat Z) : Prop where
  /-- `Projector.herm` has type `Pᴴ = P`. -/
  herm : Pᴴ = P
  /-- `Projector.idem` has type `P*P = P`. -/
  idem : P*P = P

lemma Projector.psd (h : Projector P) : P.PosSemidef := by
  have h' := posSemidef_conjTranspose_mul_self P
  rwa [h.herm,h.idem] at h'

variable [DecidableEq Z]

lemma Projector.compl (h : Projector P) : Projector (1-P) := by
  refine ⟨by rw [conjTranspose_sub,conjTranspose_one,h.herm],?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.idem,sub_self,sub_zero]

/-- `price` is given by `s • (1:Mat Z) + t • Q`. -/
def price (s t : ℝ) (Q : Mat Z) := s • (1:Mat Z) + t • Q
/-- `adj` is given by `(s+t) • (1:Mat Z) - t • Q`. -/
def adj (s t : ℝ) (Q : Mat Z) := (s+t) • (1:Mat Z) - t • Q

lemma Projector.price_psd (h : Projector Q) (hs : 0 ≤ s) (ht : 0 ≤ s + t) :
    (Pooled.price s t Q).PosSemidef := by
  have hh := (h.compl.psd.smul hs).add (h.psd.smul ht)
  rw [smul_sub,add_smul,show s • (1:Mat Z) - s • Q + (s • Q + t • Q) =
    s • (1:Mat Z) + t • Q by abel] at hh
  exact hh

lemma Projector.product (h : Projector Q) (s t : ℝ) :
    price s t Q * adj s t Q = (s*(s+t)) • (1 : Mat Z) := by
  unfold Pooled.price adj
  rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,h.idem,
    smul_smul,mul_add,add_mul,mul_comm t s]
  simp only [add_smul]
  abel

lemma sandwich (h : Projector P) (ha : P * Q * P = α • P) (s t : ℝ) :
    P * adj s t Q * P = (s+(1-α)*t) • P := by
  rw [adj,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    Matrix.smul_mul,h.idem,Matrix.smul_mul,ha,smul_smul,← sub_smul]
  congr 1
  ring

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
