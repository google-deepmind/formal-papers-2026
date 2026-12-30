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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqDetector
public import Papers.quantum_learning_and_measurement.LearnBridgeCqContinuous

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cauchy tests on a classical record and finite quantum output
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

open scoped Classical in
/-- Fields of `Reading` for cauchy tests on a classical record and finite quantum output: `J`,
`ask`. -/
structure Reading (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I] where
  /-- `Reading.J` has type `Type`. -/
  J : Type
  [finiteJ : Fintype J]
  /-- `Reading.ask` has type `Test Ω I J`. -/
  ask : Test Ω I J

attribute [instance] Reading.finiteJ

open scoped Classical in
/-- `Uniform` is given by `∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ D : Reading Ω I,
|D.ask.value (Q (z n)) - D.ask.value (Q (z m))| < ε`. -/
def Uniform (z : ℕ → X) (Q : X → State Ω I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ D : Reading Ω I,
    |D.ask.value (Q (z n)) - D.ask.value (Q (z m))| < ε

open scoped Classical in
/-- `Half` is given by `∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, half (Q (z n)) (Q (z m)) < ε`.
-/
def Half (z : ℕ → X) (Q : X → State Ω I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, half (Q (z n)) (Q (z m)) < ε

open scoped Classical in
theorem Uniform.half (h : Uniform z Q) (ht : ∀ x, (Q x).total = 1) : Half z Q := by
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  refine ⟨N,fun n hn m hm => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine half_le _ _ ((ht _).trans (ht _).symm) (half_pos he).le fun J fJ D => ?_
  exact (hN n hn m hm ⟨J,D⟩).le

open scoped Classical in
theorem Uniform.varying (h : Uniform z Q) {i j : ℕ → ℕ}
    (hi : ∀ n, n ≤ i n) (hj : ∀ n, n ≤ j n)
    (D : ℕ → Reading Ω I) :
    Tendsto (fun n => (D n).ask.value (Q (z (i n))) - (D n).ask.value (Q (z (j n))))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h ε he
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hN _ (hn.trans (hi n)) _ (hn.trans (hj n)) _

open scoped Classical in
theorem Uniform.of_varying (h : ∀ i j : ℕ → ℕ, (∀ n, n ≤ i n) → (∀ n, n ≤ j n) →
    ∀ D : ℕ → Reading Ω I, Tendsto
      (fun n => (D n).ask.value (Q (z (i n))) - (D n).ask.value (Q (z (j n))))
        atTop (𝓝 0)) :
    Uniform z Q := by
  by_contra hh
  unfold Uniform at hh
  push Not at hh
  obtain ⟨ε,he,hN⟩ := hh
  choose i hi j hj D hf using hN
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (h i j hi hj D) ε he).exists
  rw [Real.dist_eq,sub_zero] at hn
  exact (not_lt.mpr (hf n)) hn


end Subsequence
end QuantumLearning.Control.Cq
end

end Papers.quantum_learning_and_measurement
