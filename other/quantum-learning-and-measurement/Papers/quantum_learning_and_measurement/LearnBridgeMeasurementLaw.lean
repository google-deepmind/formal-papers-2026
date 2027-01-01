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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineState

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Detector event probabilities and the density of their full record law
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
open QuantumLearning.Control.Feedback (measurable_positive)
open QuantumLearning.Control.Readout (Detector sqrt_effect)
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Y : Type} [MeasurableSpace Y] (A : Detector Y H F) (D : Setting H G)
    [FiniteDimensional ℂ H] [Nontrivial H]

open scoped Classical in
/-- `read` is given by `A.law (average D z) fun L => (average_effect D z L).symm ▸ integral_nonneg
fun _ => sq_nonneg _`. -/
def read (z : Line) := A.law (average D z) fun L =>
  (average_effect D z L).symm ▸ integral_nonneg fun _ => sq_nonneg _

omit [Nontrivial H] in
open scoped Classical in
theorem read_apply (z : Line) {s : Set Y} (hs : MeasurableSet s) :
    read A D z s =
      ENNReal.ofReal (∫ g, ‖A.branch s (D.out g z.1 (√z.2) 1)‖^2 ∂seeds) := by
  rw [read,Detector.law_apply _ _ _ hs,average_effect]

open scoped Classical in
instance read_prob (z : Line) : IsProbabilityMeasure (read A D z) where
  measure_univ := by rw [read,Detector.law_univ,average_total,ENNReal.ofReal_one]

open scoped Classical in
theorem weight_int (z : Line) :
    Integrable (weight (density A) D z) (control A) := by
  unfold weight
  simp_rw [← average_effect]
  exact (average D z).integrable_comp (density A).integrable

open scoped Classical in
theorem read_density (z : Line) :
    read A D z = (control A).withDensity
      (fun y => ENNReal.ofReal (weight (density A) D z y)) := by
  ext s hs
  rw [read,Detector.law_apply _ _ _ hs,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (weight_int A D z).integrableOn
      (Eventually.of_forall fun y => weight_nonneg _ _ _ _)]
  unfold weight
  simp_rw [← average_effect]
  rw [(average D z).integral_comp_comm (density A).integrable.integrableOn,density_effect A hs]

open scoped Classical in
theorem read_integral (z : Line) (f : Y → ℝ) :
    (∫ y, f y ∂read A D z) = ∫ y, weight (density A) D z y * f y ∂control A := by
  rw [read_density,integral_withDensity_eq_integral_toReal_smul₀
    (weight_int A D z).aemeasurable.ennreal_ofReal (Eventually.of_forall
      fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (weight_nonneg _ _ _ _),smul_eq_mul]

open scoped Classical in
theorem read_integrable (z : Line) {f : Y → ℝ} (h : Integrable f (read A D z)) :
    Integrable (fun y => weight (density A) D z y * f y) (control A) := by
  rw [read_density] at h
  have h₁ := (integrable_withDensity_iff_integrable_smul₀
    (weight_int A D z).aemeasurable.real_toNNReal).mp h
  simpa only [NNReal.smul_def,Real.coe_toNNReal _ (weight_nonneg _ _ _ _),smul_eq_mul] using h₁


end Archive
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
