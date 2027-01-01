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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectionDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The averaged Gaussian output as a positive functional on the receiver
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

omit [Nontrivial H] [FiniteDimensional ℂ H] in
open scoped Classical in
theorem state_int (z : Line) (L : Op H) :
    Integrable (fun g => state (D.out g z.1 (√z.2) 1) L) seeds := by
  let v (g : Seed) := D.out g z.1 (√z.2) 1
  have hv : Readout.Prepared v := D.prepared _ _
  have hs : StronglyMeasurable (fun g => state (v g) L) :=
    Complex.continuous_re.comp_stronglyMeasurable
      (hv.strong.inner (L.continuous.comp_stronglyMeasurable hv.strong))
  refine Integrable.of_bound hs.aestronglyMeasurable ‖L‖
    (Eventually.of_forall fun g => ?_)
  change ‖(inner ℂ (v g) (L (v g))).re‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  simpa [hv.unit] using L.le_opNorm (v g)

open scoped Classical in
/-- `average` in the averaged Gaussian output as a positive functional on the receiver. -/
def average (z : Line) : Op H →L[ℝ] ℝ := by
  haveI : FiniteDimensional ℝ (Op H) := FiniteDimensional.trans ℝ ℂ _
  refine LinearMap.toContinuousLinearMap {
    toFun := fun L => ∫ g, state (D.out g z.1 (√z.2) 1) L ∂seeds
    map_add' := fun L R => ?_
    map_smul' := fun c L => ?_ }
  · simp_rw [map_add]
    rw [integral_add (state_int D z L) (state_int D z R)]
  simp_rw [map_smul,integral_smul]
  rfl

omit [Nontrivial H] in
open scoped Classical in
theorem average_effect (z : Line) (L : H →L[ℂ] F) :
    average D z (effect L) = ∫ g, ‖L (D.out g z.1 (√z.2) 1)‖^2 ∂seeds := by
  simp_rw [← state_effect]
  rfl

omit [Nontrivial H] in
open scoped Classical in
theorem average_total (z : Line) : average D z 1 = 1 := by
  change (∫ g, state (D.out g z.1 (√z.2) 1) 1 ∂seeds) = 1
  simp [state_one,D.out_unit _ _ _ zero_le_one]


end Archive
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
