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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateCount
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkDemand

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Actual charges of adaptive screening and their expectation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}
variable {steps : Fin (L + 1) → ℕ}

open scoped Classical in
/-- `asked` is given by `if live B T v t V w i.val then width ι * steps i else 0`. -/
def asked (B : BinaryDevice) (T : Tuning M G) (v t : ℝ) (V : Feature ι)
    (w : Sheet ι steps) (i : Fin (L + 1)) :=
  if live B T v t V w i.val then width ι * steps i else 0

open scoped Classical in
/-- `work` is given by `∑ i, asked B T v t V w i`. -/
def work (B : BinaryDevice) (T : Tuning M G) (v t : ℝ) (V : Feature ι)
    (w : Sheet ι steps) := ∑ i, asked B T v t V w i

open scoped Classical in
/-- `meanWork` is given by `(Project.observeBatch B T P s t ℓ).avg fun data => (screen B T P a.val
steps).avg fun w => B.κ * (work B T (scale ι M s) t (Project.estimator B T s t ℓ data a) w:ℝ)`. -/
def meanWork (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (s t : ℝ)
    (a : Project.Index ℓ) (steps : Fin (L + 1) → ℕ) :=
  (Project.observeBatch B T P s t ℓ).avg fun data =>
    (screen B T P a.val steps).avg fun w =>
      B.κ * (work B T (scale ι M s) t (Project.estimator B T s t ℓ data a) w:ℝ)

open scoped Classical in
theorem work_eq (B : BinaryDevice) (T : Tuning M G) (v t : ℝ) (V : Feature ι)
    (w : Sheet ι steps) :
    B.κ * (work B T v t V w:ℝ) =
      width ι * ∑ i : Fin (L+1), steps i * B.κ * mark (live B T v t V w i.val) := by
  rw [work,Nat.cast_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold asked mark
  split <;> push_cast <;> ring

open scoped Classical in
theorem meanWork_eq (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (s t : ℝ)
    (a : Project.Index ℓ) (steps : Fin (L + 1) → ℕ) :
    meanWork B T P s t a steps =
      width ι * ∑ i : Fin (L+1), steps i * B.κ * probability B T P s t a steps i.val := by
  simp only [meanWork,work_eq,Law.left,Law.sum_avg,probability]

open scoped Classical in
theorem extra_bound (hl : Trim x N L) (ht : 0 < t) (hh : 0 ≤ h) :
    (↑(L+1:ℕ) : ℝ) * (Real.log x * surcharge t h) ≤
      8 * (Real.log x)^2 * surcharge t h := by
  have hl' := hl.log_pos
  have := surcharge_nonneg ht hh
  rw [← mul_assoc,Nat.cast_add,Nat.cast_one]
  refine mul_le_mul_of_nonneg_right ?_ this
  exact (mul_le_mul_of_nonneg_right hl.length hl'.le).trans_eq (by ring)


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
