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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputLinearDisk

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

/-- `detector` is given by `Complex.reCLM - (2*u^2) • Complex.imCLM`. -/
def detector (u : ℝ) : ℂ →L[ℝ] ℝ := Complex.reCLM - (2*u^2) • Complex.imCLM

theorem detector_eval (u : ℝ) (z : ℂ) :
    detector u z = z.re - 2*u^2*z.im := rfl

theorem detector_weight (u : ℝ) :
    (detector u : ℂ → ℝ) = echoSlope (echoTwoWeight u) := by
  funext z
  rw [detector_eval,echoSlope,echoTwoWeight_sq]
  ring

theorem detector_norm (u : ℝ) : ‖detector u‖ = Real.sqrt (1+4*u^4) := by
  have he : 16*(echoTwoWeight u)^4 = 4*u^4 := by
    rw [show (echoTwoWeight u)^4 = ((echoTwoWeight u)^2)^2 by ring,echoTwoWeight_sq]
    ring
  rw [← he]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    rw [Real.norm_eq_abs,abs_le]
    refine ⟨neg_le.mp ?_,?_⟩
    · rw [← map_neg,detector_weight]
      simpa only [norm_neg] using echoSlope_bound (echoTwoWeight u) (-z)
    rw [detector_weight]
    exact echoSlope_bound _ _
  · obtain ⟨w,hw,he⟩ := (echoSlope_max (echoTwoWeight u)).1
    rw [← he,← detector_weight]
    exact (le_abs_self _).trans (((detector u).le_opNorm w).trans
      (mul_le_of_le_one_right (norm_nonneg _) hw))

theorem detector_size (hu : u ^ 2 ≤ 1 / 4) :
    ‖detector u‖ ≤ 1 + 2*u^4 ∧ 1 + 2*u^4 ≤ 3/2 := by
  rw [detector_norm]
  exact ⟨Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (2*u^4)]⟩,
    by nlinarith [sq_nonneg (u^2)]⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
