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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateBudget
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkKeep

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The chance of retaining one mode conditional on its projected estimate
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
/-- `live` is given by `∀ a : Fin (L+1), a.val < i → survive B T v t V (w a)`. -/
def live (B : BinaryDevice) (T : Tuning M G) (v t : ℝ) (V : Feature ι)
    (w : Sheet ι steps) (i : ℕ) : Prop :=
  ∀ a : Fin (L+1), a.val < i → survive B T v t V (w a)

open scoped Classical in
/-- `final` is given by `live B T v t V w (L+1)`. -/
def final (B : BinaryDevice) (T : Tuning M G) (v t : ℝ) (V : Feature ι)
    (w : Sheet ι steps) : Prop := live B T v t V w (L+1)

open scoped Classical in
theorem Trim.last (hl : Trim x N L) :
    Real.exp (-rung x L L) ≤ 1/x^2 := by
  have hx := zero_lt_one.trans hl.adapt.large
  rw [endpoint,Info.depth,Info.depth,Real.exp_neg,one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,Real.log_pow]
  push_cast
  linarith [le_max_right (1:ℝ) (Real.log x),le_max_left (1:ℝ) (Real.log x)]

open scoped Classical in
theorem Valid.accuracy (hb : Valid B t h x N steps) : 0 < t := (hb.available 0).accuracy

variable [Nonempty ι]

open scoped Classical in
theorem retained (T : Tuning M G) (hb : Valid B t h x N steps)
    (hg : Geometry P n U v h) (V : Feature ι) (i : Fin (L + 1))
    (E : Sheet ι steps → Prop) (he : ∀ w, E w → survive B T v t V (w i)) (p : ℕ) :
    (screen B T P n steps).avg (fun w => mark (E w)) * t^p ≤
      keepFactor ι * (Real.exp (-rung x L i.val) * t^p + t^p * fraction t (gap (target P n) U)) +
      gap V U ^ p := by
  have ht := hb.accuracy
  have hk := keepFactor_one ι
  have hf := fraction_nonneg ht (gap_nn (target P n) U)
  have hh := gap_nn V U
  have hx := Real.exp_pos (-rung x L i.val)
  have hu := gap_nn (target P n) U
  have h1 : (screen B T P n steps).avg (fun w => mark (E w)) * t^p ≤ t^p :=
    mul_le_of_le_one_left (pow_nonneg ht.le _) (Law.upper _ fun _ => mark_le _)
  rcases le_total (gap V U) t with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rcases le_total (gap (target P n) U) t with hm | hm
    · refine (mul_le_mul_of_nonneg_right (Law.mono _ fun w => mark_mono (he w))
        (pow_nonneg ht.le _)).trans ?_
      rw [screen_one B T P n steps i (fun y => mark (survive B T v t V y))]
      refine (mul_le_mul_of_nonneg_right (small T hg (hb.available i) hm h)
        (pow_nonneg ht.le _)).trans_eq ?_
      rw [fraction_small ht hm,keepFactor]
      ring
    rw [fraction_large ht hm,mul_one]
    exact h1.trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hk))
  exact le_add_of_nonneg_of_le (mul_nonneg (zero_le_one.trans hk) (by positivity))
    (h1.trans (pow_le_pow_left₀ ht.le h _))


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
