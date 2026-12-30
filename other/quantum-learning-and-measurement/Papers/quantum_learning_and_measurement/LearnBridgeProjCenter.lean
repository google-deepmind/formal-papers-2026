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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjAxis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Euclidean error envelopes after centering, coordinate projection and scalar weighting
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

open scoped Classical in
/-- `centered` is given by `f x - L.avg f`. -/
def centered (L : Law X) (f : X → ℝ) (x : X) := f x - L.avg f

open scoped Classical in
theorem centered_zero (L : Law X) (f : X → ℝ) : L.avg (centered L f) = 0 := by
  unfold centered
  rw [Law.sub,Law.const,sub_self]

open scoped Classical in
theorem centered_error (L : Law X) (f : X → ℝ) (x : ℝ) (p : ℕ) :
    L.avg (fun y => |centered L f y|^p) ≤
      (2^p * 2) * L.avg (fun y => |f y-x|^p) := by
  have hl := L.avg_abs (fun y => f y-x)
  rw [Law.sub,Law.const] at hl
  have ht := (pow_le_pow_left₀ (abs_nonneg _) hl p).trans
    (average_power L _ (fun y => abs_nonneg _) _)
  have he (y : X) : |centered L f y| ≤ |f y - x| + |L.avg f - x| := by
    rw [centered,← sub_sub_sub_cancel_right (f y) (L.avg f) x]
    exact abs_sub _ _
  refine (L.mono fun y => power_pair (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (he y) p).trans ?_
  rw [Law.left,Law.add,Law.const,mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (by positivity)

open scoped Classical in
/-- `fluctuation` is given by `r * axis a (F x - Original.mean L F)`. -/
def fluctuation (L : Law X) (F : X → Feature ι) (a : Axis ι) (r : ℝ) (x : X) :=
  r * axis a (F x - Original.mean L F)

omit [Fintype ι] in
open scoped Classical in
theorem fluctuation_zero (L : Law X) (F : X → Feature ι) (a : Axis ι) (r : ℝ) :
    L.avg (fluctuation L F a r) = 0 := by
  unfold fluctuation
  simp only [map_sub,axis_mean,Law.left,Law.sub,Law.const,sub_self,mul_zero]

open scoped Classical in
theorem fluctuation_bound (L : Law X) (F : X → Feature ι) (a : Axis ι) (r : ℝ)
    (U : Feature ι) (j : ℕ) :
    Samples.moment L (fluctuation L F a r) (2*j) ≤
      (r^2)^j * ((2^(2*j) * 2) * L.avg (fun y => Original.size (F y-U)^(2*j))) := by
  let f (x : X) := axis a (F x)
  have h (y : X) :
      fluctuation L F a r y ^ (2*j) = (r^2)^j * |centered L f y|^(2*j) := by
    rw [fluctuation,map_sub,axis_mean,mul_pow,← pow_mul,(even_two_mul j).pow_abs]
    rfl
  simp only [Samples.moment,h,Law.left]
  refine mul_le_mul_of_nonneg_left ((centered_error L f (axis a U) (2*j)).trans
    (mul_le_mul_of_nonneg_left (L.mono fun y => ?_) (by positivity))) (by positivity)
  have hx := axis_le a (F y-U)
  rw [map_sub] at hx
  exact pow_le_pow_left₀ (abs_nonneg _) hx _


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
