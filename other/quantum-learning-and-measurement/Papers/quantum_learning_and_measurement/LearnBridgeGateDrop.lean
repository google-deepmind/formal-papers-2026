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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateDamped

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The loss from returning the projected estimate after any rejection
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
theorem missed_residual (T : Tuning M G) (hb : Valid B t h x N steps)
    (hg : Geometry P n U v h) (V : Feature ι) (hp : 1 ≤ p) :
    (screen B T P n steps).avg (fun w => mark (¬final B T v t V w)) *
      gap (target P n) U ^ p ≤ stopCost ι (large T ι v) p *
        (t^p * fraction t (gap (target P n) U) + gap V U ^ p) := by
  have hu := gap_nn (target P n) U
  have he := gap_nn V U
  have ht := hb.accuracy
  have hf := fraction_nonneg ht hu
  have ha : 1 ≤ large T ι v := by linarith [large_ge T ι hg.lower]
  have hA := zero_lt_one.trans_le ha
  have hd := damping_nn ι hA p
  have hs := zero_lt_one.trans_le (stopCost_ge ι hA p)
  have hh : (screen B T P n steps).avg (fun w => mark (¬final B T v t V w)) *
      gap (target P n) U ^ p ≤ gap (target P n) U ^ p :=
    mul_le_of_le_one_left (pow_nonneg hu _) (Law.upper _ fun _ => mark_le _)
  rcases le_total (gap (target P n) U) (large T ι v * t) with h | h
  · refine hh.trans ((moderate hu ht ha hp h).trans
      (mul_le_mul ?_ (le_add_of_nonneg_right (by positivity)) (by positivity) hs.le))
    unfold stopCost
    linarith [show 0 ≤ (4:ℝ)^p by positivity]
  rcases le_total (gap V U) (gap (target P n) U/4) with H | H
  · rw [fraction_large ht ((le_mul_of_one_le_left ht.le ha).trans h),mul_one]
    refine (damped T hb hg h H p).trans
      (mul_le_mul ?_ (le_add_of_nonneg_right (by positivity)) (by positivity) hs.le)
    unfold stopCost
    linarith [show 0 ≤ (4:ℝ)^p by positivity,pow_nonneg hA.le p]
  refine hh.trans ((pow_le_pow_left₀ hu (show gap (target P n) U ≤ 4 * gap V U by linarith)
      p).trans ?_)
  rw [mul_pow]
  refine mul_le_mul ?_ (le_add_of_nonneg_left (by positivity)) (by positivity) hs.le
  unfold stopCost
  linarith [pow_nonneg hA.le p]

open scoped Classical in
/-- `rejectionCost` is given by `2^p * (stopCost ι A p + 1)`. -/
def rejectionCost (ι : Type) [Fintype ι] (A : ℝ) (p : ℕ) :=
  2^p * (stopCost ι A p + 1)

open scoped Classical in
theorem rejectionCost_nn (ι : Type) [Fintype ι] (ha : 0 < A) (p : ℕ) :
    0 ≤ rejectionCost ι A p := by
  have := zero_lt_one.trans_le (stopCost_ge ι ha p)
  unfold rejectionCost
  positivity

open scoped Classical in
theorem dropped (T : Tuning M G) (hb : Valid B t h x N steps)
    (hg : Geometry P n U v h) (V : Feature ι) (hp : 1 ≤ p) :
    (screen B T P n steps).avg (fun w => mark (¬final B T v t V w)) *
      gap V (target P n) ^ p ≤ rejectionCost ι (large T ι v) p *
        (t^p * fraction t (gap (target P n) U) + gap V U ^ p) := by
  have hh := triangle (target P n) U V
  rw [gap_comm U V,gap_comm (target P n) V] at hh
  have he := power_pair (gap_nn _ _) (gap_nn _ _) (gap_nn _ _) hh p
  refine (mul_le_mul_of_nonneg_left he
    ((screen B T P n steps).nonneg fun w => mark_pos (¬final B T v t V w))).trans ?_
  rw [mul_left_comm,mul_add,rejectionCost,mul_assoc,add_mul (stopCost _ _ _),one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (missed_residual T hb hg V hp)
    ((mul_le_of_le_one_left (pow_nonneg (gap_nn _ _) _)
      (Law.upper _ fun _ => mark_le _)).trans ?_)) (by positivity)
  exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg hb.accuracy.le _)
    (fraction_nonneg hb.accuracy (gap_nn _ _)))


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
