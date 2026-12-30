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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkReport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Expected preparation charge and all reporting moments with noisy feedback
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

variable [Nonempty ι]

open scoped Classical in
/-- `reportFactor` is given by `factor T ι j * (1 + Real.exp 1 * (j.factorial * liftFactor T ι ^
j))`. -/
def reportFactor (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  factor T ι j * (1 + Real.exp 1 * (j.factorial * liftFactor T ι ^ j))

open scoped Classical in
theorem reportFactor_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) :
    0 < reportFactor T ι j := by
  have := factor_pos T ι j
  have := liftFactor_pos T ι
  unfold reportFactor
  positivity

open scoped Classical in
theorem adaptive_moment (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (j : ℕ) (ht : 0 < t) (hk : 1 ≤ k * B.κ * t) :
    (reportLaw B T P n k).avg (fun y => near (result B y) (target P n)^j) ≤
      reportFactor T ι j * t^j := by
  rw [reportLaw,joint_avg]
  refine le_trans (Law.mono _ (fun w => pilot_conditional B T P n j ht hk w)) ?_
  rw [Law.left,Law.add,Law.const,Law.right]
  have hp := zero_lt_one.trans_le (extraScale_ge T ι (pilot B T P n) k)
  have h := (mul_le_mul_of_nonneg_right (envelope_mean (pilot B T P n) k)
    (pow_nonneg hp.le j)).trans (extraScale_decay T ι (pilot B T P n) j k)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h)
    (mul_nonneg (factor_pos T ι j).le (pow_nonneg ht.le _))).trans_eq ?_
  unfold reportFactor
  ring

open scoped Classical in
theorem adaptive_used (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (hk : 0 < k) :
    (reportLaw B T P n k).avg (fun y => B.κ * (used y:ℝ)) ≤
      k * B.κ * (1 + width ι * (2 + liftFactor T ι * (k*B.κ) * (B.ρ + T.amp^2*P.both n))) := by
  have hA := liftFactor_pos T ι
  have hκ := B.contrast
  rw [reportLaw,joint_avg]
  simp only [used,Nat.cast_add,Nat.cast_mul,Law.const,Law.left,Law.add]
  have hh := repeats_mean (pilot B T P n) (mul_nonneg hA.le (Nat.cast_nonneg k)) hk
  have hp := mul_le_mul_of_nonneg_left (pilot_upper B T P n)
    (by positivity : 0 ≤ liftFactor T ι * k)
  have h := hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (width ι)))) hκ.le).trans_eq ?_
  ring


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
