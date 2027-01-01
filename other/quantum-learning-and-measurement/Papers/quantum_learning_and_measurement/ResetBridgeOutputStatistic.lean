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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputDetection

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
open NormedSpace
variable {X Y : Mat Qubit} {u t v : ℝ} {z : ℂ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Certification
variable {P Q : Mat (Qubit × Qubit)}

/-- `statistic` is given by `2 * X 0 1`. -/
def statistic (X : Mat Qubit) : ℂ := 2 * X 0 1

theorem statistic_bound (hx : X.IsHermitian) :
    ‖statistic X‖ ≤ traceNorm X := by
  obtain ⟨z,_,hu,he⟩ := equator_optimal hx
  have h := witness_trace X (channel_iso_norm hu)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h
  exact h

theorem statistic_disk (hx : X.PosSemidef) (ht : X.trace = 1) :
    ‖statistic X‖ ≤ 1 := by
  have h := statistic_bound hx.isHermitian
  rwa [traceNorm,CFC.abs_of_nonneg _ hx.nonneg,ht,Complex.one_re] at h

theorem statistic_distance (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    ‖statistic X - statistic Y‖ ≤ 2 * (traceNorm (X-Y)/2) := by
  rw [statistic,statistic,← _root_.mul_sub,← Matrix.sub_apply,mul_div_cancel₀ _ (by norm_num :
      (2:ℝ) ≠ 0)]
  exact statistic_bound (hx.sub hy)

theorem plus_apply (P : Mat (Qubit × Qubit)) :
    unitAmpApply P echoPlus = echoTwoPlus P := by
  ext i j
  simp [unitAmpApply,echoPlus,echoTwoPlus_apply,Fin.sum_univ_two]
  ring

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
