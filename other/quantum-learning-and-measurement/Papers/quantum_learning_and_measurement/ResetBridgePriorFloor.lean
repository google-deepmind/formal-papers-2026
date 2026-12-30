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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorLogMoment
public import Papers.quantum_learning_and_measurement.ResetBridgeObstructMonotone

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {q : Coordinates (Half B × P) κ} {p : Source B P → Set W → ℝ}
  {u : W → I} {h M : ℝ} {t : W → κ → ℝ}
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts
variable {p' : List Port} {S : Mat (B × P) → Sq p' ℂ}
variable {H : Mat (Half B × P)} {x : κ → ℝ}
omit [Nonempty B] [Nonempty P]

theorem prior_floor (ha : Admissible H) :
    ((1:ℝ)/2) • (1 : Mat (B × P)) ≤ (split P (halves B)).base H := by
  let s := split P (halves B)
  have hx : IsSelfAdjoint (s.signed H) := by
    unfold IsSelfAdjoint
    rw [s.adjoint,ha.1.star_eq]
  have hu := algebraMap_mono (Mat (B × P)) ((s.signed_norm H).trans ha.2)
  have hb := (neg_le_neg hu).trans (IsSelfAdjoint.neg_algebraMap_norm_le_self _ hx)
  rw [Algebra.algebraMap_eq_smul_one] at hb
  change _ ≤ 1 + s.signed H
  have he : (1 : Mat (B × P)) + -(((1:ℝ)/2) • (1 : Mat (B × P))) =
      ((1:ℝ)/2) • (1 : Mat (B × P)) := by
    rw [← sub_eq_add_neg,sub_eq_iff_eq_add,← add_smul]
    norm_num
  exact he.symm.le.trans (add_le_add le_rfl hb)

theorem prior_copies (ha : Admissible H) (g : Packing n S) (hu : S 1 = 1) :
    ((1:ℝ)/2)^n • (1 : Mat (Fin n → history p')) ≤
      _root_.Papers.quantum_learning_and_measurement.Phase.copies n (S ((split P (halves B)).base
          H)) := by
  have hp : 0 ≤ ((1:ℝ)/2) • (1 : Mat (B × P)) :=
    smul_nonneg (by norm_num) zero_le_one
  have he (X : Mat (B × P)) :
      g.apply (_root_.Papers.quantum_learning_and_measurement.Phase.copies n X) =
          _root_.Papers.quantum_learning_and_measurement.Phase.copies n (S X) :=
    g.tensor (fun _ => X)
  have hb := g.apply.monotone (Reuse.Compete.copies_le
    (Matrix.nonneg_iff_posSemidef.mp hp) (prior_floor ha) n)
  change g.apply (_root_.Papers.quantum_learning_and_measurement.Phase.copies n (((1:ℝ)/2) • 1)) ≤
      g.apply (_root_.Papers.quantum_learning_and_measurement.Phase.copies n ((split P (halves
          B)).base H)) at hb
  rwa [_root_.Papers.quantum_learning_and_measurement.Phase.copies_smul,g.apply.map_smul_of_tower,
      he,hu,
    _root_.Papers.quantum_learning_and_measurement.Phase.copies_one,he] at hb

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
