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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateReject
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkDrop

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Damp the loss of a falsely rejected large residual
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
/-- `damping` is given by `keepFactor ι * attenuation A * p.factorial * (A^2)^p`. -/
def damping (ι : Type) [Fintype ι] (A : ℝ) (p : ℕ) :=
  keepFactor ι * attenuation A * p.factorial * (A^2)^p

open scoped Classical in
theorem damping_nn (ι : Type) [Fintype ι] (ha : 0 < A) (p : ℕ) :
    0 ≤ damping ι A p := by
  have := attenuation_nn ha
  unfold damping keepFactor
  positivity

open scoped Classical in
theorem damped (T : Tuning M G) (hb : Valid B t h x N steps)
    (hg : Geometry P n U v h) (hu : large T ι v * t ≤ gap (target P n) U)
    (he : gap V U ≤ gap (target P n) U / 4) (p : ℕ) :
    (screen B T P n steps).avg (fun w => mark (¬final B T v t V w)) *
      gap (target P n) U ^ p ≤ damping ι (large T ι v) p * t^p := by
  have ha : 0 < large T ι v := by linarith [large_ge T ι hg.lower]
  have hd := attenuation_nn ha
  have ht := hb.accuracy
  have hk : 0 ≤ keepFactor ι := by unfold keepFactor; positivity
  have hx := power_le_exp p (gap_nn (target P n) U)
    (by positivity : 0 < (large T ι v)^2 * t)
  rw [show gap (target P n) U / (large T ι v ^ 2 * t) =
    exponent (large T ι v) 1 t (gap (target P n) U) by unfold exponent; ring] at hx
  refine (mul_le_mul (miss T hb hg hu he) hx (pow_nonneg (gap_nn _ _) _) (by positivity)).trans_eq
      ?_
  rw [mul_assoc (keepFactor _ * _),← mul_assoc (Real.exp _),← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul,mul_pow,damping]
  ring

open scoped Classical in
/-- `stopCost` is given by `1 + (A^p + 4^p + damping ι A p)`. -/
def stopCost (ι : Type) [Fintype ι] (A : ℝ) (p : ℕ) :=
  1 + (A^p + 4^p + damping ι A p)

open scoped Classical in
theorem stopCost_ge (ι : Type) [Fintype ι] (ha : 0 < A) (p : ℕ) :
    1 ≤ stopCost ι A p := by
  have := damping_nn ι ha p
  unfold stopCost
  exact le_add_of_nonneg_right (by positivity)

open scoped Classical in
theorem moderate (hu : 0 ≤ u) (ht : 0 < t) (ha : 1 ≤ A) (hp : 1 ≤ p) (h : u ≤ A * t) :
    u^p ≤ A^p * (t^p * fraction t u) := by
  rcases le_total u t with hh | hh
  · exact (fraction_power ht hu hh hp).trans (le_mul_of_one_le_left
      (mul_nonneg (pow_nonneg ht.le p) (fraction_nonneg ht hu)) (one_le_pow₀ ha))
  rw [fraction_large ht hh,mul_one,← mul_pow]
  exact pow_le_pow_left₀ hu h p


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
