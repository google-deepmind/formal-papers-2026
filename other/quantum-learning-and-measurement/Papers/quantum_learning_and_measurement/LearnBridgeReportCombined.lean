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

public import Papers.quantum_learning_and_measurement.LearnBridgeReportGuarantee

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform control of reporting costs and aggregated supplements
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Reporting
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}

open scoped Classical in
/-- `correction` is given by `if single then supplement T P s δ ℓ j n else 0`. -/
def correction (T : Tuning M G) (P : Spectrum ι M) (s δ : ℝ)
    (ℓ j : ℕ) (n : ℤ) (single : Bool) :=
  if single then supplement T P s δ ℓ j n else 0

open scoped Classical in
/-- `correctionCost` is given by `rawCost T ι j * 2^j * (2^j * (4 * (8*M)^j * geom 1 + (4*M)^j))`.
-/
def correctionCost (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  rawCost T ι j * 2^j * (2^j * (4 * (8*M)^j * geom 1 + (4*M)^j))

variable [Nonempty ι]

open scoped Classical in
theorem unitCost_nn (T : Tuning M G) (hm : 0 ≤ M) (j : ℕ) :
    0 ≤ unitCost T ι j :=
  add_nonneg (plannedCost_nn _ hm _) (pilotCost_nn _ _)

open scoped Classical in
theorem correction_nn (T : Tuning M G) (P : Spectrum ι M) (s δ : ℝ)
    (ℓ j : ℕ) (n : ℤ) (single : Bool) : 0 ≤ correction T P s δ ℓ j n single := by
  unfold correction
  split
  · exact supplement_nn _ _ _ _ _ _ _
  exact le_rfl

open scoped Classical in
theorem total_correction (T : Tuning M G) (hp : Moment P s) (hj : 2 ≤ j)
    (δ : ℝ) (J : ℕ) (single : Bool) :
    ∑ ℓ ∈ range (J+1), ∑ i : Project.Index ℓ, correction T P s δ ℓ j i.val single ≤
      correctionCost T ι j * δ^(2*j) := by
  have hh (ℓ : ℕ) (n : ℤ) : correction T P s δ ℓ j n single ≤ supplement T P s δ ℓ j n := by
    unfold correction
    split
    · exact le_rfl
    exact supplement_nn _ _ _ _ _ _ _
  refine (sum_le_sum fun ℓ _ => sum_le_sum fun i _ => hh ℓ i.val).trans ?_
  simp only [supplement,← mul_sum]
  rw [correctionCost,mul_right_comm (rawCost T ι j * 2^j) _ (δ^(2*j))]
  exact mul_le_mul_of_nonneg_left (extra_sum hp hj J)
    (mul_nonneg (mul_nonneg (rawCost_nn (ι:=ι) T j) (by positivity : 0 ≤ (2:ℝ)^j)) ((even_two_mul
        j).pow_nonneg δ))


end Reporting
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
