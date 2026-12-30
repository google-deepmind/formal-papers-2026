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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkFailure
public import Papers.quantum_learning_and_measurement.LearnBridgeAdaptiveRepeats

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A two-level pilot under exactly the same detector channel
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
/-- `liftFactor` is given by `4 * (1 + (T.sensitivity ι)⁻¹)`. -/
def liftFactor (T : Tuning M G) (ι : Type) [Fintype ι] :=
  4 * (1 + (T.sensitivity ι)⁻¹)

open scoped Classical in
theorem liftFactor_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] :
    0 < liftFactor T ι := by
  have := T.sensitivity_pos ι
  unfold liftFactor
  positivity

open scoped Classical in
theorem liftFactor_ge (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] :
    4 ≤ liftFactor T ι := by
  have := inv_pos.mpr (T.sensitivity_pos ι)
  unfold liftFactor
  linarith

open scoped Classical in
/-- `pilot` is given by `seen B (T.rate P n)`. -/
def pilot (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) :=
  seen B (T.rate P n)

open scoped Classical in
theorem pilot_law (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (f : Bool → ℝ) :
    (coin (pilot B T P n)).avg f =
      (Tuning.choice ι).avg (fun i => (B.noisy (coin (T.hit P n i))).avg f) := by
  simp only [pilot,← seen_channel]
  have he (p : Set.Icc (0:ℝ) 1) : (coin (seen B p)).avg f =
      B.b*f true + (1-B.b-B.κ)*f false + B.κ*(coin p).avg f := by
    simp [Law.avg,coin,seen]
    ring
  simp only [he,Law.add,Law.const,Law.left,T.mixture P n f]

open scoped Classical in
theorem pilot_lower (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) :
    B.κ * (B.ρ + P.both n) ≤ liftFactor T ι * (pilot B T P n).val / 4 := by
  have hs := T.sensitivity_pos ι
  have h := (le_div_iff₀' hs).mpr (T.rate_lower P n)
  have he : P.both n ≤ (T.sensitivity ι)⁻¹ * (T.rate P n).val :=
    by rwa [inv_mul_eq_div]
  rw [pilot,seen_value,liftFactor]
  have hr := (T.rate P n).property.1
  have hρ := B.rho_nonneg
  linarith [mul_le_mul_of_nonneg_left he B.contrast.le,
    mul_nonneg B.contrast.le hr,mul_nonneg B.contrast.le (mul_nonneg (inv_nonneg.mpr hs.le) hρ)]

open scoped Classical in
theorem pilot_upper (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) :
    (pilot B T P n).val ≤ B.κ * (B.ρ + T.amp^2 * P.both n) := by
  rw [pilot,seen_value]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (T.rate_upper P n)) B.contrast.le

open scoped Classical in
/-- `depth` is given by `repeats (liftFactor T ι * k) w`. -/
def depth (T : Tuning M G) (ι : Type) [Fintype ι] (w : Outcomes k) :=
  repeats (liftFactor T ι * k) w

open scoped Classical in
theorem depth_lower (T : Tuning M G) (ι : Type) [Fintype ι] (w : Outcomes k) :
    k + liftFactor T ι * k * count w ≤ (depth T ι w : ℝ) :=
  repeats_lower _ _


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
