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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateRetention

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summing the exact exponential rejection probabilities over arbitrary depth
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
/-- `attenuation` is given by `(1 - Real.exp (-(1/A)))⁻¹`. -/
def attenuation (A : ℝ) := (1 - Real.exp (-(1/A)))⁻¹

open scoped Classical in
theorem attenuation_nn (ha : 0 < A) : 0 ≤ attenuation A :=
  inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
    simp only [one_div, Left.neg_nonpos_iff, inv_nonneg]
    positivity)))

open scoped Classical in
theorem decay_sum (ha : 0 < A) (ht : 0 < t) (hu : A * t ≤ u) (L : ℕ) :
    ∑ i : Fin (L+1), Real.exp (-exponent A (i.val+1) t u) ≤
      attenuation A * Real.exp (-exponent A 1 t u) := by
  let z := Real.exp (-(1/A))
  have hz : z < 1 := Real.exp_lt_one_iff.mpr (by
    simp only [one_div, Left.neg_neg_iff, inv_pos]
    positivity)
  have hs := hasSum_geometric_of_lt_one (show 0 ≤ z from (Real.exp_pos _).le) hz
  have hx : 1/A ≤ exponent A 1 t u := by
    unfold exponent
    field_simp
    exact hu
  have hi (i : ℕ) : Real.exp (-exponent A (i+1) t u) ≤
      z^i * Real.exp (-exponent A 1 t u) := by
    rw [show z = Real.exp (-(1/A)) from rfl,← Real.exp_natCast_mul,← Real.exp_add,
      Real.exp_le_exp]
    have he : exponent A (i+1) t u = i * exponent A 1 t u + exponent A 1 t u := by
      unfold exponent
      ring
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) i)]
  refine (sum_le_sum fun i _ => hi i.val).trans ?_
  rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun i => z^i)]
  exact mul_le_mul_of_nonneg_right ((hs.summable.sum_le_tsum _
    (fun _ _ => pow_nonneg (Real.exp_pos _).le _)).trans_eq hs.tsum_eq) (Real.exp_pos _).le

open scoped Classical in
theorem miss (T : Tuning M G) (hb : Valid B t h x N steps)
    (hg : Geometry P n U v h) (hu : large T ι v * t ≤ gap (target P n) U)
    (he : gap V U ≤ gap (target P n) U / 4) :
    (screen B T P n steps).avg (fun w => mark (¬final B T v t V w)) ≤
      keepFactor ι * attenuation (large T ι v) *
        Real.exp (-exponent (large T ι v) 1 t (gap (target P n) U)) := by
  have hs (w : Sheet ι steps) : mark (¬ final B T v t V w) ≤
      ∑ i, mark (¬ survive B T v t V (w i)) := by
    refine mark_union ?_
    intro hh
    by_contra! hf
    exact hh (fun i _ => hf i)
  refine (Law.mono _ hs).trans ?_
  rw [Law.sum_avg]
  have hh (i : Fin (L+1)) :
      (screen B T P n steps).avg (fun w => mark (¬ survive B T v t V (w i))) ≤
        keepFactor ι * Real.exp (-exponent (large T ι v) (i.val+1) t (gap (target P n) U)) := by
    rw [screen_one B T P n steps i (fun y => mark (¬survive B T v t V y))]
    exact failure T hg (hb.available i) hu he
  refine (sum_le_sum fun i _ => hh i).trans ?_
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay_sum (by linarith [large_ge T ι hg.lower])
    hb.accuracy hu L) (by unfold keepFactor; positivity)


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
