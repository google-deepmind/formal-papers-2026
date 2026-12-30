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

public import Papers.quantum_learning_and_measurement.LearnBridgeAdaptiveRepeats

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The inverse-square count bound in terms of true spectral power
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k m : ℕ}

variable {A c q : ℝ}

/-- `cutoff` is given by `min 1 (c/4)`. -/
def cutoff (c : ℝ) := min 1 (c/4)

theorem cutoff_pos (hc : 0 < c) : 0 < cutoff c := lt_min zero_lt_one (by positivity)

theorem cutoff_le (c : ℝ) : cutoff c ≤ 1 := min_le_left _ _

theorem cutoff_lower (hq : 0 ≤ q) (hp : c * q ≤ p.val) :
    cutoff c * q ≤ p.val / 4 := by
  have h := mul_le_mul_of_nonneg_right (min_le_right 1 (c/4)) hq
  unfold cutoff
  linarith

theorem cutoff_scale (hc : 0 < c) (hA : 0 ≤ A) (hq : 0 ≤ q) (hp : c * q ≤ p.val) :
    1/(1+A*p.val/4)^2 ≤ 1/(cutoff c)^2 * (1/(1+A*q)^2) := by
  have hd := cutoff_pos hc
  have he : cutoff c * (1 + A*q) ≤ 1+A*p.val/4 := by
    linarith [cutoff_le c,mul_le_mul_of_nonneg_left (cutoff_lower hq hp) hA]
  rw [div_mul_div_comm,one_mul,← mul_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) he 2)

theorem cutoff_exp (hc : 0 < c) (hq : 0 ≤ q) (hp : c * q ≤ p.val) (k : ℕ) :
    Real.exp (-(k:ℝ)*p.val/4) ≤
      1/(cutoff c)^2 * Real.exp (-cutoff c*k*q) := by
  have hd := cutoff_pos hc
  refine le_trans (b := Real.exp (-cutoff c*k*q)) (Real.exp_le_exp.mpr ?_) ?_
  · linarith [mul_le_mul_of_nonneg_left (cutoff_lower hq hp) (Nat.cast_nonneg (α := ℝ) k)]
  apply le_mul_of_one_le_left (Real.exp_pos _).le
  exact (one_le_div (by positivity)).mpr (pow_le_one₀ hd.le (cutoff_le c))

theorem cutcount (hk : 0 < k) (hA : 0 ≤ A) (hc : 0 < c) (hq : 0 ≤ q)
    (hp : c * q ≤ p.val) :
    (iid (coin p) k).avg (fun w => 1/(repeats A w : ℝ)^2) ≤
      (1/(cutoff c)^2)/(k:ℝ)^2 * (1/(1+A*q)^2 + Real.exp (-cutoff c*k*q)) := by
  refine (inverse_mean hk hA p).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (cutoff_scale hc hA hq hp) (cutoff_exp hc hq hp k))
    (by positivity : (0:ℝ) ≤ 1/k^2)).trans_eq (by ring)


end Samples
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
