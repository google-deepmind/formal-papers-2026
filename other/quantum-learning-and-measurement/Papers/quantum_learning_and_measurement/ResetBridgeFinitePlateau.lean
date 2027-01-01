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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteInvisible

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}

lemma early {d : ℕ} (hr : 0 < R) (h : R ≤ d ^ 2) :
    Block.Learn.target d R ε = (d:ℝ)^3 / Real.sqrt R / ε^2 := by
  rw [Block.Learn.target]
  have hs : Real.sqrt R ≤ d :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast h⟩
  rw [max_eq_right]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by ring)

lemma plateau {d : ℕ} (hr : 0 < R) (h : d ^ 2 ≤ R) :
    Block.Learn.target d R ε = (d:ℝ)^2 / ε^2 := by
  rw [Block.Learn.target]
  have hs : (d:ℝ) ≤ Real.sqrt R :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast h)
  rw [max_eq_left]
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring : (d:ℝ)^3 = (d:ℝ)^2 * d))
    (mul_le_mul_of_nonneg_left hs (sq_nonneg _))

/-- `smallError` is given by `1 / (4 * Block.Lower.scale)`. -/
def smallError : ℝ := 1 / (4 * Block.Lower.scale)

lemma uniform_constants (hη : 0 < η) :
    0 < smallError ∧ 0 < Block.Learn.lowerConstant ∧ 0 < Block.Learn.constant η := by
  have := Block.Lower.scale_pos
  unfold smallError Block.Learn.lowerConstant Block.Learn.constant Block.Learn.confidence
  exact ⟨by positivity,by positivity,by positivity⟩

lemma small_iff : ε < smallError ↔ Block.Lower.scale * (2*ε) < 1/2 := by
  have := Block.Lower.scale_pos
  rw [smallError,lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
