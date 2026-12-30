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

public import Papers.quantum_learning_and_measurement.LearnBridgeLogPacking
public import Papers.quantum_learning_and_measurement.LearnBridgeInstrumentDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sampling a measurable detector density on Gaussian line outputs
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick


variable {i : ι} {z z' : Line}

namespace Archive
open QuantumLearning.Control.Feedback (Instrument)
open QuantumLearning.Control.Readout (state effect state_one state_effect)
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (A : Instrument ν H F) (D : Setting H G)

open scoped Classical in
/-- `weight` is given by `∫ g, ‖A.stack y (D.out g z.1 (√z.2) 1)‖^2 ∂seeds`. -/
def weight (z : Line) (y : Y) :=
  ∫ g, ‖A.stack y (D.out g z.1 (√z.2) 1)‖^2 ∂seeds

omit [IsProbabilityMeasure ν] in
open scoped Classical in
theorem weight_nonneg (z : Line) (y : Y) : 0 ≤ weight A D z y :=
  integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure ν] in
open scoped Classical in
theorem norm_sum {m : ℕ} (c : Fin m → Y) (w : Fin m → ℝ)
    (ha : ∑ j, w j • effect (A.stack (c j)) = (1 : Op H)) (v : H) :
    ∑ j, w j * ‖A.stack (c j) v‖^2 = ‖v‖^2 := by
  simp_rw [← state_effect]
  have hh := congrArg (state v) ha
  simpa only [map_sum,map_smul,smul_eq_mul,state_one] using hh

omit [CompleteSpace H] [CompleteSpace F] in
open scoped Classical in
theorem re_smul (c : ℝ) (L : H →L[ℂ] F) (v : H) : (c • L) v = c • L v := rfl

open scoped Classical in
/-- `sampled` in sampling a measurable detector density on Gaussian line outputs. -/
def sampled {m : ℕ} (c : Fin m → Y) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ha : ∑ j, w j • effect (A.stack (c j)) = (1 : Op H)) : Readout H F (Fin m) where
  test j := √(w j) • A.stack (c j)
  total v := by
    simp only [re_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw _)]
    exact norm_sum A c w ha v

omit [IsProbabilityMeasure ν] in
open scoped Classical in
theorem mass_sampled {m : ℕ} (c : Fin m → Y) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ha : ∑ j, w j • effect (A.stack (c j)) = (1 : Op H)) (z : Line) (j : Fin m) :
    (records D (sampled A c w hw ha) z).p j = w j * weight A D z (c j) := by
  simp only [records,Readout.observed,sampled,re_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw _),
    integral_const_mul,weight]


end Archive
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
