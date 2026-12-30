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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqComplete
public import Papers.quantum_learning_and_measurement.LearnBridgeCqFormula

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fixed finite dominating law and convergence of the output densities in trace norm
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Cq
namespace Subsequence
open Calibration.Subsequence
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {X : Type*} {z : ℕ → X} {Q : X → State Ω I} {ν : Measure Y}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open QuantumLearning.Block.Lower (traceNorm)

open scoped Classical in
/-- `Integrated` has type `Prop` in A fixed finite dominating law and convergence of the output
densities in trace norm. -/
def Integrated (z : ℕ → X) (Q : X → State Ω I) : Prop :=
  ∃ Q₀ : State Ω I, Q₀.total = 1 ∧
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧
      ∃ (D : ∀ n : ℕ, Version (Q (z n)) μ) (R : Version Q₀ μ),
        Tendsto (fun n => ∫ ω, traceNorm ((D n).rho ω - R.rho ω) ∂μ) atTop (𝓝 0)

open scoped Classical in
theorem Half.integrated (h : Half z Q) (ht : ∀ x, (Q x).total = 1) : Integrated z Q := by
  let Q₀ := h.limit ht
  let ν := Measure.sum (fun n => (Q (z n)).law)
  obtain ⟨μ,hμ,hν,_⟩ := exists_isFiniteMeasure_absolutelyContinuous (ν + Q₀.law)
  have hh (n : ℕ) : (Q (z n)).law ≪ μ := by
    have h₁ : (Q (z n)).law ≪ ν := Measure.absolutelyContinuous_sum_right
      (μs := fun m => (Q (z m)).law) n .rfl
    exact h₁.trans ((Measure.absolutelyContinuous_of_le
      (le_add_of_nonneg_right (bot_le : 0 ≤ Q₀.law))).trans hν)
  obtain ⟨R⟩ := version_exists (P := Q₀) ((Measure.absolutelyContinuous_of_le
    (le_add_of_nonneg_left (bot_le : 0 ≤ ν))).trans hν)
  let D := fun n => Classical.choice (version_exists (hh n))
  refine ⟨Q₀,h.total ht,μ,hμ,D,R,?_⟩
  have he (n) : (∫ ω, traceNorm ((D n).rho ω - R.rho ω) ∂μ) =
      half (Q (z n)) Q₀ * 2 := by
    rw [half_formula ((ht _).trans (h.total ht).symm) (D n) R]
    ring
  simp_rw [he]
  simpa only [zero_mul] using (h.convergence ht).mul (tendsto_const_nhds (x := (2:ℝ)))


end Subsequence
end QuantumLearning.Control.Cq
end

end Papers.quantum_learning_and_measurement
